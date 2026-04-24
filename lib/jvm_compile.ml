(* AST -> JVM class file.

   Walks the well-typed AST (see [Typecheck.check]) and emits real JVM
   bytecode, packaged into a [Jvm_class.class_file] ready to serialize.

   Design notes:
   - All methods are ACC_PUBLIC | ACC_STATIC.
   - Main is "([Ljava/lang/String;)V" with slot 0 reserved for args.
   - Booleans use VT_Integer (JVM treats them as 32-bit ints).
   - String concatenation is desugared to StringBuilder.
   - Forward branches emit a placeholder u2=0 which is fixed up in-place
     once the target offset is known.
   - We record the required StackMapTable frames during emission by
     snapshotting the current symbolic frame at every branch target and
     at fall-through points after unconditional jumps. We always emit
     full_frame entries for simplicity. *)

open Ast
open Jvm_class

(* ---------- Helpers for writing big-endian integers into Buffer/Bytes ---------- *)

let put_u1 (buf : Buffer.t) (n : int) : unit =
  Buffer.add_char buf (Char.chr (n land 0xff))

let put_u2 (buf : Buffer.t) (n : int) : unit =
  Buffer.add_char buf (Char.chr ((n lsr 8) land 0xff));
  Buffer.add_char buf (Char.chr (n land 0xff))

let put_s2 (buf : Buffer.t) (n : int) : unit =
  (* signed 16-bit *)
  let u = if n < 0 then n + 0x10000 else n in
  put_u2 buf u

let patch_u2 (code : Buffer.t) (pos : int) (v : int) : unit =
  (* Buffer doesn't support in-place patching — we build into a Bytes
     later. For now, track patches and apply them when we finalize. *)
  ignore code; ignore pos; ignore v;
  ()

(* We instead build the code as a Bytes-backed structure that supports
   patch. Simplest: use a Buffer and convert to bytes once, then apply
   patches to the bytes. *)

(* ---------- JVM opcodes used ---------- *)

let op_iconst_m1 = 0x02
let op_iconst_0  = 0x03
let op_iconst_1  = 0x04
(* let op_iconst_2  = 0x05 *)
(* let op_iconst_3  = 0x06 *)
(* let op_iconst_4  = 0x07 *)
(* let op_iconst_5  = 0x08 *)
let op_bipush    = 0x10
let op_sipush    = 0x11
let op_ldc       = 0x12
let op_ldc_w     = 0x13
let op_iload     = 0x15
let op_aload     = 0x19
let op_iload_0   = 0x1a
(* 0x1b..0x1d iload_1..3 *)
let op_aload_0   = 0x2a
(* 0x2b..0x2d aload_1..3 *)
let op_istore    = 0x36
let op_astore    = 0x3a
let op_istore_0  = 0x3b
(* 0x3c..0x3e istore_1..3 *)
let op_astore_0  = 0x4b
(* 0x4c..0x4e astore_1..3 *)
let op_pop       = 0x57
let op_dup       = 0x59
let op_iadd      = 0x60
let op_isub      = 0x64
let op_imul      = 0x68
let op_idiv      = 0x6c
let op_irem      = 0x70
let op_ineg      = 0x74
let op_ixor      = 0x82
let op_ifeq      = 0x99
let op_ifne      = 0x9a
(* let op_iflt      = 0x9b *)
(* let op_ifge      = 0x9c *)
(* let op_ifgt      = 0x9d *)
(* let op_ifle      = 0x9e *)
let op_if_icmpeq = 0x9f
let op_if_icmpne = 0xa0
let op_if_icmplt = 0xa1
let op_if_icmpge = 0xa2
let op_if_icmpgt = 0xa3
let op_if_icmple = 0xa4
let op_goto      = 0xa7
let op_ireturn   = 0xac
let op_areturn   = 0xb0
let op_return    = 0xb1
let op_getstatic = 0xb2
let op_invokevirtual = 0xb6
let op_invokespecial = 0xb7
let op_invokestatic  = 0xb8
let op_new           = 0xbb

(* ---------- Access flags ---------- *)

let acc_public = 0x0001
let acc_static = 0x0008
let acc_super  = 0x0020

(* ---------- Descriptor helpers ---------- *)

let desc_of_ty = function
  | TInt -> "I"
  | TBool -> "Z"
  | TString -> "Ljava/lang/String;"
  | TVoid -> "V"

let method_descriptor (params : ty list) (ret : ty) : string =
  "(" ^ String.concat "" (List.map desc_of_ty params) ^ ")" ^ desc_of_ty ret

(* ---------- Verification type from our ty ---------- *)

let vtype_of_ty (t : ty) : verification_type =
  match t with
  | TInt | TBool -> VT_Integer
  | TString -> VT_Object "java/lang/String"
  | TVoid -> VT_Top

(* ---------- Symbolic local slot map ---------- *)

(* Each local slot holds a single-word value (int/bool/ref).
   [s_vt] is the verification type for StackMapTable purposes; for
   most slots this is derived from [s_ty], but the main method's args
   slot uses [s_vt = VT_Object "[Ljava/lang/String;"] even though its
   [s_ty] is TString as a placeholder. *)
type slot_info = {
  s_ty : ty;
  s_vt : verification_type;
}

(* ---------- Per-method compilation state ---------- *)

type code_state = {
  sigs : (string, ty list * ty) Hashtbl.t;
  class_name : string;
  cp : cp_builder;
  code : Buffer.t;             (* raw bytecode being built *)
  mutable patches : (int * int) list;
    (* (byte_offset, target_offset) to patch as signed u2 branch = target-site *)
  (* symbolic frame *)
  mutable stack : verification_type list;
    (* top of stack is head of list *)
  mutable max_stack : int;
  (* locals: slot index -> slot_info *)
  locals : (int, slot_info) Hashtbl.t;
  mutable next_slot : int;
  mutable max_locals : int;
  (* Scopes: list of (name -> slot) frames, innermost first. *)
  mutable scopes : (string, int) Hashtbl.t list;
  (* StackMapTable data: map from target_offset -> frame snapshot.
     We always use the frame AT the target (captured when the branch was
     emitted) — but if multiple branches target the same offset, we just
     keep one (they should agree because the verifier requires that). *)
  mutable frames : (int * verification_type list * verification_type list) list;
}

let state_create sigs class_name cp : code_state = {
  sigs; class_name; cp;
  code = Buffer.create 64;
  patches = [];
  stack = [];
  max_stack = 0;
  locals = Hashtbl.create 16;
  next_slot = 0;
  max_locals = 0;
  scopes = [Hashtbl.create 8];
  frames = [];
}

let here (st : code_state) : int = Buffer.length st.code

let push_stack (st : code_state) (vt : verification_type) : unit =
  st.stack <- vt :: st.stack;
  let depth = List.length st.stack in
  if depth > st.max_stack then st.max_stack <- depth

let pop_stack (st : code_state) : verification_type =
  match st.stack with
  | x :: rest -> st.stack <- rest; x
  | [] -> failwith "jvm_compile: stack underflow"

let pop_n (st : code_state) (n : int) : unit =
  for _ = 1 to n do ignore (pop_stack st) done

(* Emit raw bytes at current position. *)
let emit_u1 (st : code_state) (n : int) : unit = put_u1 st.code n
let emit_u2 (st : code_state) (n : int) : unit = put_u2 st.code n
let emit_s2 (st : code_state) (n : int) : unit = put_s2 st.code n

(* Emit a branch: opcode + placeholder u2 that will be patched later. *)
let emit_branch (st : code_state) (op : int) (target : int) : unit =
  let site = here st in
  emit_u1 st op;
  emit_u2 st 0;   (* placeholder *)
  (* record patch: we'll compute delta = target - site once target known.
     For now, we only call this with known targets (backward branches) or
     with a sentinel -1, and then we record a forward patch differently. *)
  st.patches <- (site, target) :: st.patches

(* For forward branches we don't know the target yet; we return a pending
   handle (the opcode site) and resolve later. *)
let emit_branch_forward (st : code_state) (op : int) : int =
  let site = here st in
  emit_u1 st op;
  emit_u2 st 0;
  site

let resolve_forward (st : code_state) (site : int) (target : int) : unit =
  st.patches <- (site, target) :: st.patches

let apply_patches (st : code_state) : bytes =
  let code_bytes = Buffer.to_bytes st.code in
  List.iter (fun (site, target) ->
    let delta = target - site in
    let u = if delta < 0 then delta + 0x10000 else delta in
    Bytes.set code_bytes (site + 1) (Char.chr ((u lsr 8) land 0xff));
    Bytes.set code_bytes (site + 2) (Char.chr (u land 0xff))
  ) st.patches;
  code_bytes

(* ---------- Frame snapshot helpers ---------- *)

(* Produce the locals list in slot order 0..max_slot_in_use-1.
   For slots that have never been assigned (reserved but unused), fill
   with VT_Top. *)
let snapshot_locals (st : code_state) : verification_type list =
  let n = st.next_slot in
  let arr = Array.make (max n 0) VT_Top in
  Hashtbl.iter (fun slot si ->
    if slot < n then arr.(slot) <- si.s_vt
  ) st.locals;
  Array.to_list arr

let snapshot_frame (st : code_state) : verification_type list * verification_type list =
  (* stack list head is the TOP; the class file encoding requires
     bottom-to-top order in number_of_stack_items. Reverse. *)
  (snapshot_locals st, List.rev st.stack)

let record_frame_at (st : code_state) (offset : int) : unit =
  (* Only record if we don't already have one for this offset. *)
  if not (List.exists (fun (o, _, _) -> o = offset) st.frames) then begin
    let (locals, stack) = snapshot_frame st in
    st.frames <- (offset, locals, stack) :: st.frames
  end

(* For forward branches: we need the frame at the TARGET, which equals
   the frame at the branch site AFTER the branch (for goto/ifeq/etc all
   of these consume their operands before branching). The state we're
   in right after emitting the branch IS the state the target will see
   along that path. But other paths may merge later — we don't attempt
   to merge; we just use the first snapshot. The verifier will check
   consistency. *)

(* ---------- Scope management ---------- *)

let push_scope (st : code_state) : unit =
  st.scopes <- Hashtbl.create 8 :: st.scopes

let pop_scope (st : code_state) : unit =
  match st.scopes with
  | _ :: rest -> st.scopes <- rest
  | [] -> failwith "jvm_compile: pop_scope on empty"

let lookup_slot (st : code_state) (x : string) : int =
  let rec go = function
    | [] -> failwith (Printf.sprintf "jvm_compile: unbound %s" x)
    | s :: rest ->
        (match Hashtbl.find_opt s x with
         | Some i -> i
         | None -> go rest)
  in
  go st.scopes

let declare_slot (st : code_state) (x : string) (t : ty) : int =
  let slot = st.next_slot in
  st.next_slot <- st.next_slot + 1;
  if st.next_slot > st.max_locals then st.max_locals <- st.next_slot;
  Hashtbl.replace st.locals slot { s_ty = t; s_vt = vtype_of_ty t };
  (match st.scopes with
   | s :: _ -> Hashtbl.replace s x slot
   | [] -> failwith "jvm_compile: declare in empty scope");
  slot

(* ---------- Type inference on already-typechecked AST ---------- *)

let rec expr_ty (st : code_state) (e : expr) : ty =
  match e with
  | EInt _ -> TInt
  | EBool _ -> TBool
  | EString _ -> TString
  | EVar x ->
      let slot = lookup_slot st x in
      (match Hashtbl.find_opt st.locals slot with
       | Some si -> si.s_ty
       | None -> failwith (Printf.sprintf "jvm_compile: slot %d missing" slot))
  | EBin (Add, a, b) ->
      let ta = expr_ty st a in
      let tb = expr_ty st b in
      (match ta, tb with
       | TString, _ | _, TString -> TString
       | _ -> TInt)
  | EBin ((Sub|Mul|Div|Mod), _, _) -> TInt
  | EBin ((Eq|Neq|Lt|Gt|Le|Ge|And|Or), _, _) -> TBool
  | EUn (Neg, _) -> TInt
  | EUn (Not, _) -> TBool
  | ECall (f, _) ->
      (match Hashtbl.find_opt st.sigs f with
       | Some (_, ret) -> ret
       | None -> failwith (Printf.sprintf "jvm_compile: unknown method %s" f))
  | EPrintln _ -> TVoid

(* ---------- Load/store/literal emission ---------- *)

let emit_iconst (st : code_state) (n : int) : unit =
  if n >= -1 && n <= 5 then
    emit_u1 st (op_iconst_0 + n)   (* note: iconst_m1 = 0x02 = iconst_0 - 1 *)
  else if n >= -128 && n <= 127 then begin
    emit_u1 st op_bipush;
    emit_u1 st (if n < 0 then n + 0x100 else n)
  end else if n >= -32768 && n <= 32767 then begin
    emit_u1 st op_sipush;
    emit_s2 st n
  end else begin
    let idx = cp_integer st.cp (Int32.of_int n) in
    if idx <= 255 then begin
      emit_u1 st op_ldc;
      emit_u1 st idx
    end else begin
      emit_u1 st op_ldc_w;
      emit_u2 st idx
    end
  end;
  push_stack st VT_Integer

let emit_iconst_check (st : code_state) (n : int) : unit =
  (* iconst_0..5 have special opcodes, iconst_m1 is 0x02 *)
  if n = -1 then (emit_u1 st op_iconst_m1; push_stack st VT_Integer)
  else emit_iconst st n

let emit_ldc_string (st : code_state) (s : string) : unit =
  let idx = cp_string st.cp s in
  if idx <= 255 then begin
    emit_u1 st op_ldc;
    emit_u1 st idx
  end else begin
    emit_u1 st op_ldc_w;
    emit_u2 st idx
  end;
  push_stack st (VT_Object "java/lang/String")

let emit_iload (st : code_state) (slot : int) : unit =
  if slot <= 3 then emit_u1 st (op_iload_0 + slot)
  else begin
    emit_u1 st op_iload;
    emit_u1 st slot
  end;
  push_stack st VT_Integer

let emit_aload (st : code_state) (slot : int) (vt : verification_type) : unit =
  if slot <= 3 then emit_u1 st (op_aload_0 + slot)
  else begin
    emit_u1 st op_aload;
    emit_u1 st slot
  end;
  push_stack st vt

let emit_istore (st : code_state) (slot : int) : unit =
  ignore (pop_stack st);
  if slot <= 3 then emit_u1 st (op_istore_0 + slot)
  else begin
    emit_u1 st op_istore;
    emit_u1 st slot
  end

let emit_astore (st : code_state) (slot : int) : unit =
  ignore (pop_stack st);
  if slot <= 3 then emit_u1 st (op_astore_0 + slot)
  else begin
    emit_u1 st op_astore;
    emit_u1 st slot
  end

(* ---------- StringBuilder descriptors ---------- *)

let sb_append_desc (t : ty) : string =
  match t with
  | TInt -> "(I)Ljava/lang/StringBuilder;"
  | TBool -> "(Z)Ljava/lang/StringBuilder;"
  | TString -> "(Ljava/lang/String;)Ljava/lang/StringBuilder;"
  | TVoid -> failwith "jvm_compile: cannot append void"

(* ---------- Expression compilation ---------- *)

let rec compile_expr (st : code_state) (e : expr) : unit =
  match e with
  | EInt n -> emit_iconst_check st n
  | EBool true ->
      emit_u1 st op_iconst_1;
      push_stack st VT_Integer
  | EBool false ->
      emit_u1 st op_iconst_0;
      push_stack st VT_Integer
  | EString s -> emit_ldc_string st s
  | EVar x ->
      let slot = lookup_slot st x in
      let si =
        match Hashtbl.find_opt st.locals slot with
        | Some si -> si
        | None -> failwith "jvm_compile: EVar slot missing"
      in
      (match si.s_ty with
       | TInt | TBool -> emit_iload st slot
       | TString -> emit_aload st slot (VT_Object "java/lang/String")
       | TVoid -> failwith "jvm_compile: var of void")
  | EBin (Add, a, b) ->
      let ta = expr_ty st a in
      let tb = expr_ty st b in
      (match ta, tb with
       | TInt, TInt ->
           compile_expr st a;
           compile_expr st b;
           emit_u1 st op_iadd;
           pop_n st 2;
           push_stack st VT_Integer
       | _ ->
           (* String concat via StringBuilder *)
           compile_string_concat st a b ta tb)
  | EBin (Sub, a, b) ->
      compile_expr st a; compile_expr st b;
      emit_u1 st op_isub;
      pop_n st 2; push_stack st VT_Integer
  | EBin (Mul, a, b) ->
      compile_expr st a; compile_expr st b;
      emit_u1 st op_imul;
      pop_n st 2; push_stack st VT_Integer
  | EBin (Div, a, b) ->
      compile_expr st a; compile_expr st b;
      emit_u1 st op_idiv;
      pop_n st 2; push_stack st VT_Integer
  | EBin (Mod, a, b) ->
      compile_expr st a; compile_expr st b;
      emit_u1 st op_irem;
      pop_n st 2; push_stack st VT_Integer
  | EUn (Neg, a) ->
      compile_expr st a;
      emit_u1 st op_ineg
      (* stack: int -> int; no change *)
  | EUn (Not, a) ->
      compile_expr st a;
      emit_u1 st op_iconst_1;
      push_stack st VT_Integer;
      emit_u1 st op_ixor;
      pop_n st 2; push_stack st VT_Integer
  | EBin ((Eq | Neq) as op, a, b) ->
      let ta = expr_ty st a in
      let tb = expr_ty st b in
      (match ta, tb with
       | TString, TString ->
           compile_expr st a;
           compile_expr st b;
           let mref = cp_methodref st.cp "java/lang/String" "equals"
                        "(Ljava/lang/Object;)Z" in
           emit_u1 st op_invokevirtual;
           emit_u2 st mref;
           pop_n st 2;
           push_stack st VT_Integer;
           if op = Neq then begin
             emit_u1 st op_iconst_1; push_stack st VT_Integer;
             emit_u1 st op_ixor;
             pop_n st 2; push_stack st VT_Integer
           end
       | _ ->
           let cmp_op = if op = Eq then op_if_icmpeq else op_if_icmpne in
           compile_expr st a;
           compile_expr st b;
           materialize_cmp st cmp_op)
  | EBin (Lt, a, b) ->
      compile_expr st a; compile_expr st b;
      materialize_cmp st op_if_icmplt
  | EBin (Gt, a, b) ->
      compile_expr st a; compile_expr st b;
      materialize_cmp st op_if_icmpgt
  | EBin (Le, a, b) ->
      compile_expr st a; compile_expr st b;
      materialize_cmp st op_if_icmple
  | EBin (Ge, a, b) ->
      compile_expr st a; compile_expr st b;
      materialize_cmp st op_if_icmpge
  | EBin (And, a, b) ->
      (* <a>; ifeq Lfalse; <b>; goto Lend; Lfalse: iconst_0; Lend:
         at Lfalse: stack has nothing (ifeq consumed a); we push 0.
         at goto target Lend: coming from <b>'s path, stack has <b>'s int.
         coming from Lfalse path, stack has 0.
         Both agree: single int on stack. *)
      compile_expr st a;
      pop_n st 1;
      let j_false = emit_branch_forward st op_ifeq in
      (* snapshot for Lfalse target; stack here has no extra, same locals *)
      let frame_at_false = snapshot_frame st in
      compile_expr st b;
      let j_end = emit_branch_forward st op_goto in
      pop_n st 1;   (* leaving path: b's value is "consumed" as we'll rejoin with 0 *)
      let false_off = here st in
      resolve_forward st j_false false_off;
      let (l, s0) = frame_at_false in
      st.frames <- (false_off, l, s0) :: st.frames;
      emit_u1 st op_iconst_0;
      push_stack st VT_Integer;
      let end_off = here st in
      resolve_forward st j_end end_off;
      let (l2, s2) = snapshot_frame st in
      st.frames <- (end_off, l2, s2) :: st.frames
  | EBin (Or, a, b) ->
      compile_expr st a;
      pop_n st 1;
      let j_true = emit_branch_forward st op_ifne in
      let frame_at_true = snapshot_frame st in
      compile_expr st b;
      let j_end = emit_branch_forward st op_goto in
      pop_n st 1;
      let true_off = here st in
      resolve_forward st j_true true_off;
      let (l, s0) = frame_at_true in
      st.frames <- (true_off, l, s0) :: st.frames;
      emit_u1 st op_iconst_1;
      push_stack st VT_Integer;
      let end_off = here st in
      resolve_forward st j_end end_off;
      let (l2, s2) = snapshot_frame st in
      st.frames <- (end_off, l2, s2) :: st.frames
  | ECall (f, args) ->
      List.iter (compile_expr st) args;
      let (ptys, ret) =
        match Hashtbl.find_opt st.sigs f with
        | Some s -> s
        | None -> failwith (Printf.sprintf "jvm_compile: unknown method %s" f)
      in
      let desc = method_descriptor ptys ret in
      let mref = cp_methodref st.cp st.class_name f desc in
      emit_u1 st op_invokestatic;
      emit_u2 st mref;
      pop_n st (List.length args);
      (match ret with
       | TVoid -> ()
       | TInt | TBool -> push_stack st VT_Integer
       | TString -> push_stack st (VT_Object "java/lang/String"))
  | EPrintln _ ->
      (* Should only appear in statement position. If it does appear as
         an expression, compile it with compile_println and leave nothing. *)
      compile_println st e

(* ---------- String concat via StringBuilder ---------- *)

and compile_string_concat (st : code_state) (a : expr) (b : expr)
    (ta : ty) (tb : ty) : unit =
  let sb_cls = "java/lang/StringBuilder" in
  let sb_init = cp_methodref st.cp sb_cls "<init>" "()V" in
  let sb_tos = cp_methodref st.cp sb_cls "toString" "()Ljava/lang/String;" in
  let append_a = cp_methodref st.cp sb_cls "append" (sb_append_desc ta) in
  let append_b = cp_methodref st.cp sb_cls "append" (sb_append_desc tb) in
  let sb_class = cp_class st.cp sb_cls in
  (* new StringBuilder *)
  emit_u1 st op_new;
  emit_u2 st sb_class;
  push_stack st (VT_Object sb_cls);
  (* dup *)
  emit_u1 st op_dup;
  push_stack st (VT_Object sb_cls);
  (* invokespecial <init>()V -- consumes one sb ref *)
  emit_u1 st op_invokespecial;
  emit_u2 st sb_init;
  pop_n st 1;
  (* eval a *)
  compile_expr st a;
  (* append *)
  emit_u1 st op_invokevirtual;
  emit_u2 st append_a;
  pop_n st 2;  (* consumes sb + a *)
  push_stack st (VT_Object sb_cls);
  (* eval b *)
  compile_expr st b;
  (* append *)
  emit_u1 st op_invokevirtual;
  emit_u2 st append_b;
  pop_n st 2;
  push_stack st (VT_Object sb_cls);
  (* toString *)
  emit_u1 st op_invokevirtual;
  emit_u2 st sb_tos;
  pop_n st 1;
  push_stack st (VT_Object "java/lang/String")

(* ---------- Materialize comparison ---------- *)

(* Stack: [.. a b], op is if_icmp* that branches to "true" when cmp holds.
   Result: stack [.. 1/0] *)
and materialize_cmp (st : code_state) (op : int) : unit =
  (* Both ints on stack; branch will pop both. *)
  pop_n st 2;
  let j_true = emit_branch_forward st op in
  let frame_pre = snapshot_frame st in  (* frame with cmp operands consumed *)
  (* false path *)
  emit_u1 st op_iconst_0;
  push_stack st VT_Integer;
  let j_end = emit_branch_forward st op_goto in
  pop_n st 1;
  (* true target *)
  let true_off = here st in
  resolve_forward st j_true true_off;
  let (l, s0) = frame_pre in
  st.frames <- (true_off, l, s0) :: st.frames;
  emit_u1 st op_iconst_1;
  push_stack st VT_Integer;
  (* end target *)
  let end_off = here st in
  resolve_forward st j_end end_off;
  let (l2, s2) = snapshot_frame st in
  st.frames <- (end_off, l2, s2) :: st.frames

(* ---------- println ---------- *)

and compile_println (st : code_state) (e : expr) : unit =
  match e with
  | EPrintln inner ->
      let t = expr_ty st inner in
      let ps_cls = "java/io/PrintStream" in
      let out_field = cp_fieldref st.cp "java/lang/System" "out"
                        "Ljava/io/PrintStream;" in
      emit_u1 st op_getstatic;
      emit_u2 st out_field;
      push_stack st (VT_Object ps_cls);
      compile_expr st inner;
      let desc = match t with
        | TInt -> "(I)V"
        | TBool -> "(Z)V"
        | TString -> "(Ljava/lang/String;)V"
        | TVoid -> failwith "jvm_compile: println of void"
      in
      let mref = cp_methodref st.cp ps_cls "println" desc in
      emit_u1 st op_invokevirtual;
      emit_u2 st mref;
      (* pops PrintStream + arg *)
      pop_n st 2
  | _ -> failwith "jvm_compile: compile_println called on non-println"

(* ---------- Statement compilation ---------- *)

let rec compile_stmt (st : code_state) (s : stmt) : unit =
  match s with
  | SVarDecl (t, x, init) ->
      let slot = declare_slot st x t in
      (match init with
       | None ->
           (* Default-initialize to match interpreter semantics. *)
           (match t with
            | TInt | TBool ->
                emit_u1 st op_iconst_0;
                push_stack st VT_Integer;
                emit_istore st slot
            | TString ->
                emit_ldc_string st "";
                emit_astore st slot
            | TVoid -> failwith "jvm_compile: void var")
       | Some e ->
           compile_expr st e;
           (match t with
            | TInt | TBool -> emit_istore st slot
            | TString -> emit_astore st slot
            | TVoid -> failwith "jvm_compile: void init"))
  | SAssign (x, e) ->
      compile_expr st e;
      let slot = lookup_slot st x in
      let si =
        match Hashtbl.find_opt st.locals slot with
        | Some s -> s
        | None -> failwith "jvm_compile: assign slot missing"
      in
      (match si.s_ty with
       | TInt | TBool -> emit_istore st slot
       | TString -> emit_astore st slot
       | TVoid -> failwith "jvm_compile: void assign")
  | SIf (c, s1, None) ->
      compile_expr st c;
      pop_n st 1;
      let j_end = emit_branch_forward st op_ifeq in
      let frame_pre = snapshot_frame st in
      compile_stmt st s1;
      let end_off = here st in
      resolve_forward st j_end end_off;
      (* Merge: at end_off, we arrived via fall-through (post-s1) or skip.
         We snapshot current frame as the target frame. Verifier requires
         consistency with the skip-path frame (which equals frame_pre). *)
      let _ = frame_pre in
      let (l, s0) = snapshot_frame st in
      st.frames <- (end_off, l, s0) :: st.frames
  | SIf (c, s1, Some s2) ->
      compile_expr st c;
      pop_n st 1;
      let j_else = emit_branch_forward st op_ifeq in
      let frame_at_else = snapshot_frame st in
      compile_stmt st s1;
      let j_end = emit_branch_forward st op_goto in
      let frame_at_end_from_s1 = snapshot_frame st in
      let else_off = here st in
      resolve_forward st j_else else_off;
      let (l1, s01) = frame_at_else in
      st.frames <- (else_off, l1, s01) :: st.frames;
      (* Reset state to frame_at_else for compiling s2 *)
      st.stack <- [];   (* stack should be empty here anyway for statements *)
      (* Note: locals may have been mutated by s1 but slots are monotonic.
         Hashtbl.locals is authoritative for types; no rollback needed. *)
      compile_stmt st s2;
      let end_off = here st in
      resolve_forward st j_end end_off;
      let (l2, s02) = frame_at_end_from_s1 in
      st.frames <- (end_off, l2, s02) :: st.frames
  | SWhile (c, body) ->
      (* Lloop: <cond>; ifeq Lend; <body>; goto Lloop; Lend: *)
      let loop_off = here st in
      let frame_at_loop = snapshot_frame st in
      st.frames <- (loop_off, fst frame_at_loop, snd frame_at_loop) :: st.frames;
      compile_expr st c;
      pop_n st 1;
      let j_end = emit_branch_forward st op_ifeq in
      let frame_at_end = snapshot_frame st in
      compile_stmt st body;
      (* emit goto loop_off — backward branch *)
      let site = here st in
      emit_u1 st op_goto;
      emit_u2 st 0;
      st.patches <- (site, loop_off) :: st.patches;
      let end_off = here st in
      resolve_forward st j_end end_off;
      let (l, s0) = frame_at_end in
      st.frames <- (end_off, l, s0) :: st.frames
  | SReturn None ->
      emit_u1 st op_return
  | SReturn (Some e) ->
      compile_expr st e;
      let t = expr_ty st e in
      (match t with
       | TInt | TBool -> emit_u1 st op_ireturn; pop_n st 1
       | TString -> emit_u1 st op_areturn; pop_n st 1
       | TVoid -> failwith "jvm_compile: return void value")
  | SExpr e ->
      (match e with
       | EPrintln _ -> compile_println st e
       | ECall (f, _) ->
           let ret =
             match Hashtbl.find_opt st.sigs f with
             | Some (_, r) -> r
             | None -> failwith "jvm_compile: unknown method"
           in
           compile_expr st e;
           if ret <> TVoid then begin
             emit_u1 st op_pop;
             pop_n st 1
           end
       | _ ->
           compile_expr st e;
           let t = expr_ty st e in
           if t <> TVoid then begin
             emit_u1 st op_pop;
             pop_n st 1
           end)
  | SBlock stmts ->
      push_scope st;
      List.iter (compile_stmt st) stmts;
      pop_scope st

(* ---------- End-of-method ---------- *)

let ends_with_return_byte (b : bytes) : bool =
  let n = Bytes.length b in
  if n = 0 then false
  else
    let last = Char.code (Bytes.get b (n - 1)) in
    last = op_return || last = op_ireturn || last = op_areturn

(* ---------- Method compilation ---------- *)

let compile_method (sigs : (string, ty list * ty) Hashtbl.t)
                   (class_name : string)
                   (cp : cp_builder)
                   (m : method_decl) : method_entry =
  let st = state_create sigs class_name cp in
  (* Slots for parameters. For main, slot 0 is String[] (reserved). *)
  if m.m_is_main then begin
    (* Reserve slot 0 for String[] args. For StackMapTable purposes, the
       verification type is the array class "[Ljava/lang/String;". *)
    let slot = st.next_slot in
    st.next_slot <- st.next_slot + 1;
    if st.next_slot > st.max_locals then st.max_locals <- st.next_slot;
    Hashtbl.replace st.locals slot
      { s_ty = TString;    (* placeholder; never read by our code *)
        s_vt = VT_Object "[Ljava/lang/String;" };
    (* Don't add to scope since "args" isn't referenced in our subset. *)
    ignore slot
  end else begin
    List.iter (fun p ->
      let _ = declare_slot st p.p_name p.p_ty in ()
    ) m.m_params
  end;
  List.iter (compile_stmt st) m.m_body;
  let raw = apply_patches st in
  (* Ensure the method ends with a return instruction. *)
  let code_bytes =
    if ends_with_return_byte raw then raw
    else begin
      let extra =
        match m.m_ret with
        | TVoid -> Bytes.make 1 (Char.chr op_return)
        | TInt | TBool ->
            let b = Bytes.create 2 in
            Bytes.set b 0 (Char.chr op_iconst_0);
            Bytes.set b 1 (Char.chr op_ireturn);
            b
        | TString ->
            (* push "" then areturn *)
            let idx = cp_string st.cp "" in
            if idx <= 255 then begin
              let b = Bytes.create 3 in
              Bytes.set b 0 (Char.chr op_ldc);
              Bytes.set b 1 (Char.chr idx);
              Bytes.set b 2 (Char.chr op_areturn);
              b
            end else begin
              let b = Bytes.create 4 in
              Bytes.set b 0 (Char.chr op_ldc_w);
              Bytes.set b 1 (Char.chr ((idx lsr 8) land 0xff));
              Bytes.set b 2 (Char.chr (idx land 0xff));
              Bytes.set b 3 (Char.chr op_areturn);
              b
            end
      in
      Bytes.cat raw extra
    end
  in
  (* Sort frames by offset; dedupe by keeping first. We also need to
     filter frames that target an offset past the code end (shouldn't
     happen) and drop any frame at offset 0 (implicit entry frame). *)
  let frames =
    st.frames
    |> List.filter (fun (o, _, _) -> o > 0 && o < Bytes.length code_bytes)
    |> List.sort_uniq (fun (a, _, _) (b, _, _) -> compare a b)
    |> List.map (fun (o, l, s) ->
         { smf_offset = o; smf_locals = l; smf_stack = s })
  in
  let descriptor =
    if m.m_is_main then "([Ljava/lang/String;)V"
    else method_descriptor (List.map (fun p -> p.p_ty) m.m_params) m.m_ret
  in
  let max_stack =
    (* Conservative: what we tracked. If emission added a trailing
       iconst_0; ireturn, we may need +1. *)
    max st.max_stack 1
  in
  let max_locals = max st.max_locals 1 in
  {
    me_access = acc_public lor acc_static;
    me_name = m.m_name;
    me_descriptor = descriptor;
    me_max_stack = max_stack;
    me_max_locals = max_locals;
    me_code = code_bytes;
    me_stack_map_frames = frames;
  }

(* ---------- Build the class_file ---------- *)

let build_sigs (cls : class_decl) : (string, ty list * ty) Hashtbl.t =
  let t = Hashtbl.create 8 in
  List.iter (fun (m : method_decl) ->
    let ptys = List.map (fun p -> p.p_ty) m.m_params in
    Hashtbl.replace t m.m_name (ptys, m.m_ret)
  ) cls.c_methods;
  t

(* We also need to emit a default public <init>()V so the class is
   instantiable (main class files from javac include one). The JVM
   doesn't strictly require it if no one instantiates the class, but
   many class viewers / verifiers look for it. It's cheap to add. *)

let default_init (cp : cp_builder) : method_entry =
  let code = Buffer.create 8 in
  put_u1 code op_aload_0;
  put_u1 code op_invokespecial;
  let mref = cp_methodref cp "java/lang/Object" "<init>" "()V" in
  put_u2 code mref;
  put_u1 code op_return;
  {
    me_access = acc_public;
    me_name = "<init>";
    me_descriptor = "()V";
    me_max_stack = 1;
    me_max_locals = 1;
    me_code = Buffer.to_bytes code;
    me_stack_map_frames = [];
  }

let compile (prog : program) : class_file =
  let cp = cp_create () in
  let sigs = build_sigs prog in
  let methods =
    List.map (compile_method sigs prog.c_name cp) prog.c_methods
  in
  let init = default_init cp in
  {
    cf_access = acc_public lor acc_super;
    cf_this_class = prog.c_name;
    cf_super_class = "java/lang/Object";
    cf_methods = init :: methods;
    cf_cp = cp;
  }
