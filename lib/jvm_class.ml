(* JVM class file serializer.

   Target: Java 8 class files (major=52, minor=0). Emits a .class byte
   sequence per the JVM Spec §4.

   This module knows nothing about the Java-subset AST; it just builds a
   constant pool and serializes a class_file value. See [jvm_compile.ml]
   for the AST->bytecode translator that consumes this. *)

(* ---------- Constant pool ---------- *)

type cp_entry =
  | CUtf8 of string
  | CInteger of int32
  | CString of int           (* index of CUtf8 holding the string bytes *)
  | CClass of int            (* index of CUtf8 with internal class name *)
  | CNameAndType of int * int     (* (name_idx, descriptor_idx) *)
  | CFieldref of int * int        (* (class_idx, name_and_type_idx) *)
  | CMethodref of int * int       (* (class_idx, name_and_type_idx) *)

type cp_builder = {
  mutable entries : cp_entry list;  (* reverse order; head is most recent *)
  mutable count : int;              (* number of entries *)
  table : (cp_entry, int) Hashtbl.t; (* dedup *)
}

let cp_create () : cp_builder =
  { entries = []; count = 0; table = Hashtbl.create 32 }

let cp_add (cp : cp_builder) (e : cp_entry) : int =
  match Hashtbl.find_opt cp.table e with
  | Some i -> i
  | None ->
      cp.count <- cp.count + 1;
      let idx = cp.count in
      cp.entries <- e :: cp.entries;
      Hashtbl.add cp.table e idx;
      idx

let cp_utf8 (cp : cp_builder) (s : string) : int = cp_add cp (CUtf8 s)

let cp_integer (cp : cp_builder) (n : int32) : int = cp_add cp (CInteger n)

let cp_string (cp : cp_builder) (s : string) : int =
  let u = cp_utf8 cp s in
  cp_add cp (CString u)

let cp_class (cp : cp_builder) (internal : string) : int =
  let u = cp_utf8 cp internal in
  cp_add cp (CClass u)

let cp_name_and_type (cp : cp_builder) (name : string) (desc : string) : int =
  let n = cp_utf8 cp name in
  let d = cp_utf8 cp desc in
  cp_add cp (CNameAndType (n, d))

let cp_methodref (cp : cp_builder) (cls : string) (name : string) (desc : string) : int =
  let c = cp_class cp cls in
  let nt = cp_name_and_type cp name desc in
  cp_add cp (CMethodref (c, nt))

let cp_fieldref (cp : cp_builder) (cls : string) (name : string) (desc : string) : int =
  let c = cp_class cp cls in
  let nt = cp_name_and_type cp name desc in
  cp_add cp (CFieldref (c, nt))

(* ---------- Class file structure ---------- *)

type verification_type =
  | VT_Top
  | VT_Integer
  | VT_Object of string
  | VT_Null

type stack_map_frame = {
  smf_offset : int;
  smf_locals : verification_type list;
  smf_stack : verification_type list;
}

type method_entry = {
  me_access : int;
  me_name : string;
  me_descriptor : string;
  me_max_stack : int;
  me_max_locals : int;
  me_code : bytes;
  me_stack_map_frames : stack_map_frame list;
}

type class_file = {
  cf_access : int;
  cf_this_class : string;
  cf_super_class : string;
  cf_methods : method_entry list;
  cf_cp : cp_builder;
}

(* ---------- Serialization helpers ---------- *)

let add_u1 (b : Buffer.t) (n : int) : unit =
  Buffer.add_char b (Char.chr (n land 0xff))

let add_u2 (b : Buffer.t) (n : int) : unit =
  Buffer.add_char b (Char.chr ((n lsr 8) land 0xff));
  Buffer.add_char b (Char.chr (n land 0xff))

let add_u4 (b : Buffer.t) (n : int) : unit =
  Buffer.add_char b (Char.chr ((n lsr 24) land 0xff));
  Buffer.add_char b (Char.chr ((n lsr 16) land 0xff));
  Buffer.add_char b (Char.chr ((n lsr 8) land 0xff));
  Buffer.add_char b (Char.chr (n land 0xff))

let add_i32 (b : Buffer.t) (n : int32) : unit =
  let n = Int32.to_int n in
  (* Int32 fits in 32 bits of OCaml int on 64-bit platforms; mask to be safe. *)
  add_u1 b ((n lsr 24) land 0xff);
  add_u1 b ((n lsr 16) land 0xff);
  add_u1 b ((n lsr 8) land 0xff);
  add_u1 b (n land 0xff)

(* ---------- Constant pool serialization ---------- *)

let serialize_cp_entry (b : Buffer.t) (e : cp_entry) : unit =
  match e with
  | CUtf8 s ->
      add_u1 b 1;
      add_u2 b (String.length s);
      Buffer.add_string b s
  | CInteger n ->
      add_u1 b 3;
      add_i32 b n
  | CClass name_idx ->
      add_u1 b 7;
      add_u2 b name_idx
  | CString utf8_idx ->
      add_u1 b 8;
      add_u2 b utf8_idx
  | CFieldref (c, nt) ->
      add_u1 b 9;
      add_u2 b c;
      add_u2 b nt
  | CMethodref (c, nt) ->
      add_u1 b 10;
      add_u2 b c;
      add_u2 b nt
  | CNameAndType (n, d) ->
      add_u1 b 12;
      add_u2 b n;
      add_u2 b d

let serialize_cp (b : Buffer.t) (cp : cp_builder) : unit =
  (* Entries are stored reversed (most recent first). Reverse to get 1..N order. *)
  let ordered = List.rev cp.entries in
  List.iter (serialize_cp_entry b) ordered

(* ---------- Verification type serialization ---------- *)

(* Requires CClass entries for VT_Object to have been created before serializing. *)
let serialize_vtype (b : Buffer.t) (cp : cp_builder) (vt : verification_type) : unit =
  match vt with
  | VT_Top -> add_u1 b 0
  | VT_Integer -> add_u1 b 1
  | VT_Null -> add_u1 b 5
  | VT_Object cls ->
      add_u1 b 7;
      let idx = cp_class cp cls in
      add_u2 b idx

(* ---------- StackMapTable ---------- *)

let serialize_stack_map_table
    (b : Buffer.t)
    (cp : cp_builder)
    (stack_map_utf8_idx : int)
    (frames : stack_map_frame list) : unit =
  (* Build body first so we know the length. *)
  let body = Buffer.create 64 in
  add_u2 body (List.length frames);
  let rec loop prev_off = function
    | [] -> ()
    | f :: rest ->
        let offset_delta =
          if prev_off < 0 then f.smf_offset
          else f.smf_offset - prev_off - 1
        in
        (* Full frame (frame_type = 255) *)
        add_u1 body 255;
        add_u2 body offset_delta;
        add_u2 body (List.length f.smf_locals);
        List.iter (serialize_vtype body cp) f.smf_locals;
        add_u2 body (List.length f.smf_stack);
        List.iter (serialize_vtype body cp) f.smf_stack;
        loop f.smf_offset rest
  in
  loop (-1) frames;
  let body_bytes = Buffer.to_bytes body in
  add_u2 b stack_map_utf8_idx;
  add_u4 b (Bytes.length body_bytes);
  Buffer.add_bytes b body_bytes

(* ---------- Method / Code attribute ---------- *)

let serialize_method
    (b : Buffer.t)
    (cp : cp_builder)
    (code_utf8_idx : int)
    (stack_map_utf8_idx : int)
    (m : method_entry) : unit =
  add_u2 b m.me_access;
  add_u2 b (cp_utf8 cp m.me_name);
  add_u2 b (cp_utf8 cp m.me_descriptor);
  (* One attribute: Code *)
  add_u2 b 1;
  (* Build Code attribute body *)
  let code_body = Buffer.create 64 in
  add_u2 code_body m.me_max_stack;
  add_u2 code_body m.me_max_locals;
  add_u4 code_body (Bytes.length m.me_code);
  Buffer.add_bytes code_body m.me_code;
  (* exception_table_length = 0 *)
  add_u2 code_body 0;
  (* attributes on Code: StackMapTable if any frames *)
  let has_smt = m.me_stack_map_frames <> [] in
  add_u2 code_body (if has_smt then 1 else 0);
  if has_smt then
    serialize_stack_map_table code_body cp stack_map_utf8_idx m.me_stack_map_frames;
  let code_bytes = Buffer.to_bytes code_body in
  add_u2 b code_utf8_idx;
  add_u4 b (Bytes.length code_bytes);
  Buffer.add_bytes b code_bytes

(* ---------- Whole class file ---------- *)

let serialize (cf : class_file) : bytes =
  (* Ensure well-known utf8 entries exist BEFORE we snapshot the pool. The
     Code attribute's name_index and the StackMapTable name_index must be
     valid CUtf8 entries. Also pre-register this/super class entries. *)
  let cp = cf.cf_cp in
  let code_utf8 = cp_utf8 cp "Code" in
  let smt_utf8 = cp_utf8 cp "StackMapTable" in
  let this_idx = cp_class cp cf.cf_this_class in
  let super_idx = cp_class cp cf.cf_super_class in
  (* Methods: their name/descriptor utf8 entries must exist before we
     snapshot the pool. The CClass entries for VT_Object verification
     types must also exist. Add them now. *)
  List.iter (fun (m : method_entry) ->
    let _ = cp_utf8 cp m.me_name in
    let _ = cp_utf8 cp m.me_descriptor in
    List.iter (fun f ->
      List.iter (fun vt ->
        match vt with
        | VT_Object cls -> let _ = cp_class cp cls in ()
        | _ -> ()) f.smf_locals;
      List.iter (fun vt ->
        match vt with
        | VT_Object cls -> let _ = cp_class cp cls in ()
        | _ -> ()) f.smf_stack
    ) m.me_stack_map_frames
  ) cf.cf_methods;

  let b = Buffer.create 1024 in
  (* magic *)
  add_u4 b 0xCAFEBABE;
  (* minor, major *)
  add_u2 b 0;
  add_u2 b 52;
  (* constant_pool_count = N + 1 *)
  add_u2 b (cp.count + 1);
  serialize_cp b cp;
  (* access_flags, this_class, super_class *)
  add_u2 b cf.cf_access;
  add_u2 b this_idx;
  add_u2 b super_idx;
  (* interfaces_count *)
  add_u2 b 0;
  (* fields_count *)
  add_u2 b 0;
  (* methods *)
  add_u2 b (List.length cf.cf_methods);
  List.iter (serialize_method b cp code_utf8 smt_utf8) cf.cf_methods;
  (* class attributes_count *)
  add_u2 b 0;
  Buffer.to_bytes b

let write_file (path : string) (data : bytes) : unit =
  let oc = open_out_bin path in
  output_bytes oc data;
  close_out oc
