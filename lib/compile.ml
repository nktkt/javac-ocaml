(* AST -> bytecode compiler.

   The program is assumed to be well-typed (Typecheck.check has already
   succeeded). We still inspect types where the instruction choice depends
   on them: addition dispatches to ADD_I vs CONCAT, and System.out.println
   dispatches to PRINTLN_I / PRINTLN_B / PRINTLN_S. *)

open Ast
open Bytecode

(* ---------- Code buffer ---------- *)

(* OCaml 5.1 doesn't ship Dynarray in the stdlib yet, so a tiny growable
   instruction buffer here. We need index-based patching for forward jumps,
   so a pure list won't do. *)

type code_buf = {
  mutable arr : instr array;
  mutable len : int;
}

let buf_create () : code_buf =
  { arr = Array.make 16 POP; len = 0 }

let buf_len (b : code_buf) : int = b.len

let buf_grow (b : code_buf) : unit =
  let new_cap = max 16 (Array.length b.arr * 2) in
  let new_arr = Array.make new_cap POP in
  Array.blit b.arr 0 new_arr 0 b.len;
  b.arr <- new_arr

let buf_add (b : code_buf) (i : instr) : int =
  if b.len >= Array.length b.arr then buf_grow b;
  let idx = b.len in
  b.arr.(idx) <- i;
  b.len <- b.len + 1;
  idx

let buf_set (b : code_buf) (i : int) (ins : instr) : unit =
  b.arr.(i) <- ins

let buf_get (b : code_buf) (i : int) : instr =
  b.arr.(i)

let buf_to_array (b : code_buf) : instr array =
  Array.sub b.arr 0 b.len

(* ---------- Compilation environment ---------- *)

(* Stack of scopes; each scope maps name -> slot index. [next_slot] is the
   next free slot and also the running local count. *)
type cenv = {
  scopes : (string, int) Hashtbl.t list ref;
  mutable next_slot : int;
  mutable max_slot : int;   (* tracks max slot ever used + 1 for n_locals *)
  sigs : (string, ty list * ty) Hashtbl.t;  (* method name -> (param tys, ret ty) *)
}

let make_env sigs : cenv =
  { scopes = ref [Hashtbl.create 8];
    next_slot = 0;
    max_slot = 0;
    sigs }

let push_scope (env : cenv) : unit =
  env.scopes := Hashtbl.create 8 :: !(env.scopes)

let pop_scope (env : cenv) : unit =
  match !(env.scopes) with
  | _ :: rest -> env.scopes := rest
  | [] -> failwith "compile: pop_scope on empty scope stack"

let rec lookup_slot (scopes : (string, int) Hashtbl.t list) (x : string) : int =
  match scopes with
  | [] -> failwith (Printf.sprintf "compile: unbound variable %s" x)
  | s :: rest ->
      (match Hashtbl.find_opt s x with
       | Some i -> i
       | None -> lookup_slot rest x)

let declare_slot (env : cenv) (x : string) : int =
  let slot = env.next_slot in
  env.next_slot <- env.next_slot + 1;
  if env.next_slot > env.max_slot then env.max_slot <- env.next_slot;
  (match !(env.scopes) with
   | s :: _ -> Hashtbl.replace s x slot
   | [] -> failwith "compile: declare in empty scope stack");
  slot

(* ---------- Type inference for expressions (runs on a well-typed AST).
   We need types to pick ADD_I vs CONCAT and to pick the PRINTLN variant.
   EVar is resolved via a slot -> ty side table attached to [full_env]. *)

type full_env = {
  c : cenv;
  slot_ty : (int, ty) Hashtbl.t;
}

let rec expr_ty (fe : full_env) (e : expr) : ty =
  match e with
  | EInt _ -> TInt
  | EBool _ -> TBool
  | EString _ -> TString
  | EVar x ->
      let slot = lookup_slot !(fe.c.scopes) x in
      (match Hashtbl.find_opt fe.slot_ty slot with
       | Some t -> t
       | None -> failwith (Printf.sprintf "compile: no type for local %s" x))
  | EBin (op, a, b) ->
      (match op with
       | Add ->
           let ta = expr_ty fe a in
           let tb = expr_ty fe b in
           (match ta, tb with
            | TString, _ | _, TString -> TString
            | _ -> TInt)
       | Sub | Mul | Div | Mod -> TInt
       | Eq | Neq | Lt | Gt | Le | Ge | And | Or -> TBool)
  | EUn (Neg, _) -> TInt
  | EUn (Not, _) -> TBool
  | ECall (f, _) ->
      (match Hashtbl.find_opt fe.c.sigs f with
       | Some (_, ret) -> ret
       | None -> failwith (Printf.sprintf "compile: unknown method %s" f))
  | EPrintln _ -> TVoid

(* ---------- Emit ---------- *)

let emit (code : code_buf) (i : instr) : int = buf_add code i

(* Forward-jump patching. We emit a placeholder with a sentinel target,
   then later rewrite it in place to the real target. *)
let patch_jmp (code : code_buf) (idx : int) (target : int) : unit =
  match buf_get code idx with
  | JMP _ -> buf_set code idx (JMP target)
  | JMP_IF_FALSE _ -> buf_set code idx (JMP_IF_FALSE target)
  | JMP_IF_TRUE _ -> buf_set code idx (JMP_IF_TRUE target)
  | _ -> failwith "compile: patch_jmp: not a jump"

let here (code : code_buf) : int = buf_len code

(* ---------- Expression compilation ---------- *)

let rec compile_expr (fe : full_env) (code : code_buf) (e : expr) : unit =
  match e with
  | EInt n -> ignore (emit code (PUSH_INT n))
  | EBool b -> ignore (emit code (PUSH_BOOL b))
  | EString s -> ignore (emit code (PUSH_STR s))
  | EVar x ->
      let slot = lookup_slot !(fe.c.scopes) x in
      ignore (emit code (LOAD slot))
  | EBin (And, a, b) ->
      (* a && b with short-circuit *)
      compile_expr fe code a;
      let jf = emit code (JMP_IF_FALSE 0) in
      compile_expr fe code b;
      let jend = emit code (JMP 0) in
      patch_jmp code jf (here code);
      ignore (emit code (PUSH_BOOL false));
      patch_jmp code jend (here code)
  | EBin (Or, a, b) ->
      compile_expr fe code a;
      let jt = emit code (JMP_IF_TRUE 0) in
      compile_expr fe code b;
      let jend = emit code (JMP 0) in
      patch_jmp code jt (here code);
      ignore (emit code (PUSH_BOOL true));
      patch_jmp code jend (here code)
  | EBin (Add, a, b) ->
      let ta = expr_ty fe a in
      let tb = expr_ty fe b in
      compile_expr fe code a;
      compile_expr fe code b;
      (match ta, tb with
       | TString, _ | _, TString -> ignore (emit code CONCAT)
       | _ -> ignore (emit code ADD_I))
  | EBin (op, a, b) ->
      compile_expr fe code a;
      compile_expr fe code b;
      let ins =
        match op with
        | Sub -> SUB_I | Mul -> MUL_I | Div -> DIV_I | Mod -> MOD_I
        | Eq -> EQ | Neq -> NEQ
        | Lt -> LT_I | Gt -> GT_I | Le -> LE_I | Ge -> GE_I
        | Add | And | Or -> assert false
      in
      ignore (emit code ins)
  | EUn (Neg, a) ->
      compile_expr fe code a;
      ignore (emit code NEG_I)
  | EUn (Not, a) ->
      compile_expr fe code a;
      ignore (emit code NOT)
  | ECall (f, args) ->
      List.iter (compile_expr fe code) args;
      ignore (emit code (CALL (f, List.length args)))
  | EPrintln e ->
      let t = expr_ty fe e in
      compile_expr fe code e;
      let ins = match t with
        | TInt -> PRINTLN_I
        | TBool -> PRINTLN_B
        | TString -> PRINTLN_S
        | TVoid -> failwith "compile: println of void"
      in
      ignore (emit code ins)

(* ---------- Statement compilation ---------- *)

(* Track whether the last emitted instruction of a block is a return, so
   we can avoid appending a redundant RET_VOID at the method end.
   We just check after compiling the body whether code ends with RET/RET_VOID. *)

let ends_with_return (code : code_buf) : bool =
  if buf_len code = 0 then false
  else match buf_get code (buf_len code - 1) with
    | RET | RET_VOID -> true
    | _ -> false

let rec compile_stmt (fe : full_env) (code : code_buf) (s : stmt) : unit =
  match s with
  | SVarDecl (t, x, init) ->
      let slot = declare_slot fe.c x in
      Hashtbl.replace fe.slot_ty slot t;
      (match init with
       | None ->
           (* Default-initialize per interpreter's [default_value]. *)
           (match t with
            | TInt -> ignore (emit code (PUSH_INT 0))
            | TBool -> ignore (emit code (PUSH_BOOL false))
            | TString -> ignore (emit code (PUSH_STR ""))
            | TVoid -> failwith "compile: var of type void");
           ignore (emit code (STORE slot))
       | Some e ->
           compile_expr fe code e;
           ignore (emit code (STORE slot)))
  | SAssign (x, e) ->
      compile_expr fe code e;
      let slot = lookup_slot !(fe.c.scopes) x in
      ignore (emit code (STORE slot))
  | SIf (c, t1, None) ->
      compile_expr fe code c;
      let jf = emit code (JMP_IF_FALSE 0) in
      compile_stmt fe code t1;
      patch_jmp code jf (here code)
  | SIf (c, t1, Some t2) ->
      compile_expr fe code c;
      let jf = emit code (JMP_IF_FALSE 0) in
      compile_stmt fe code t1;
      let jend = emit code (JMP 0) in
      patch_jmp code jf (here code);
      compile_stmt fe code t2;
      patch_jmp code jend (here code)
  | SWhile (c, body) ->
      let loop_start = here code in
      compile_expr fe code c;
      let jf = emit code (JMP_IF_FALSE 0) in
      compile_stmt fe code body;
      ignore (emit code (JMP loop_start));
      patch_jmp code jf (here code)
  | SReturn None ->
      ignore (emit code RET_VOID)
  | SReturn (Some e) ->
      compile_expr fe code e;
      ignore (emit code RET)
  | SExpr e ->
      (* Evaluate for side effects; POP the result if any. *)
      (match e with
       | EPrintln _ ->
           (* println already leaves nothing. *)
           compile_expr fe code e
       | ECall (f, _) ->
           let ret =
             match Hashtbl.find_opt fe.c.sigs f with
             | Some (_, r) -> r
             | None -> failwith (Printf.sprintf "compile: unknown method %s" f)
           in
           compile_expr fe code e;
           if ret <> TVoid then ignore (emit code POP)
       | _ ->
           (* Other expression statements (shouldn't normally appear after
              typecheck, but be safe): evaluate and pop if they leave a
              value. All non-void exprs leave exactly one value. *)
           compile_expr fe code e;
           let t = expr_ty fe e in
           if t <> TVoid then ignore (emit code POP))
  | SBlock stmts ->
      push_scope fe.c;
      let saved_slot = fe.c.next_slot in
      List.iter (compile_stmt fe code) stmts;
      pop_scope fe.c;
      (* Restore next_slot so sibling blocks can reuse; max_slot is still
         tracked. Note: a real JVM would reuse; we simply allow sibling
         reuse without reclaiming for simplicity. Keep slots monotonic:
         don't roll back because we have no evidence the locals array is
         sliced. Keeping monotonic is safe and matches n_locals. *)
      ignore saved_slot
      (* Intentionally do NOT restore next_slot, to keep slot numbers
         stable for debuggers; max_slot already tracks the high-water. *)

(* ---------- Method compilation ---------- *)

let compile_method (sigs : (string, ty list * ty) Hashtbl.t) (m : method_decl)
  : method_info =
  let cenv = make_env sigs in
  let fe = { c = cenv; slot_ty = Hashtbl.create 16 } in
  (* Assign slots for parameters. *)
  List.iter (fun p ->
    let slot = declare_slot fe.c p.p_name in
    Hashtbl.replace fe.slot_ty slot p.p_ty
  ) m.m_params;
  let code = buf_create () in
  List.iter (compile_stmt fe code) m.m_body;
  (* If the method returns void and the last instruction isn't a return,
     emit a trailing RET_VOID. For non-void methods the typechecker does
     not force all paths to return; if execution falls off, we leave the
     (invalid) state to the VM. To be defensive, emit RET_VOID anyway —
     the VM would mis-handle a non-void fall-through, but the interpreter
     returns VUnit, which we would need to mirror. Match interpreter
     behavior: fall-through returns "void", so emit RET_VOID for any
     missing terminator. *)
  if not (ends_with_return code) then
    ignore (emit code RET_VOID);
  {
    mi_name = m.m_name;
    mi_ret = m.m_ret;
    mi_params = List.map (fun p -> p.p_ty) m.m_params;
    mi_n_locals = max cenv.max_slot (List.length m.m_params);
    mi_code = buf_to_array code;
    mi_is_main = m.m_is_main;
  }

(* ---------- Program compilation ---------- *)

let build_sigs (cls : class_decl) : (string, ty list * ty) Hashtbl.t =
  let t = Hashtbl.create 8 in
  List.iter (fun (m : method_decl) ->
    let ptys = List.map (fun p -> p.p_ty) m.m_params in
    Hashtbl.replace t m.m_name (ptys, m.m_ret)
  ) cls.c_methods;
  t

let compile (prog : Ast.program) : Bytecode.program =
  let sigs = build_sigs prog in
  let methods = List.map (compile_method sigs) prog.c_methods in
  { pr_methods = methods }
