(* Type checker for the Java subset.

   Scoped environments are a stack of (string, ty) Hashtbl frames. The
   innermost scope is the head of the list. Method signatures are collected
   up-front from the class so calls can be resolved regardless of source
   order. *)

open Ast

type scope = (string, ty) Hashtbl.t
type env = scope list

let new_scope () : scope = Hashtbl.create 8

let push_scope (env : env) : env = new_scope () :: env

let rec lookup (env : env) (name : string) : ty option =
  match env with
  | [] -> None
  | s :: rest ->
      (match Hashtbl.find_opt s name with
       | Some t -> Some t
       | None -> lookup rest name)

let declare (env : env) (name : string) (t : ty) : unit =
  match env with
  | [] -> failwith "internal: declare in empty env"
  | s :: _ ->
      if Hashtbl.mem s name then
        failwith (Printf.sprintf "variable %s redeclared in the same scope" name)
      else
        Hashtbl.add s name t

(* Method signature table: name -> (param tys, return ty). *)
type sig_table = (string, ty list * ty) Hashtbl.t

let build_sigs (cls : class_decl) : sig_table =
  let t = Hashtbl.create 8 in
  List.iter (fun (m : method_decl) ->
    if Hashtbl.mem t m.m_name then
      failwith (Printf.sprintf "duplicate method %s" m.m_name);
    let ptys = List.map (fun p -> p.p_ty) m.m_params in
    Hashtbl.add t m.m_name (ptys, m.m_ret)
  ) cls.c_methods;
  t

let rec check_expr (sigs : sig_table) (env : env) (e : expr) : ty =
  match e with
  | EInt _ -> TInt
  | EBool _ -> TBool
  | EString _ -> TString
  | EVar x ->
      (match lookup env x with
       | Some t -> t
       | None -> failwith (Printf.sprintf "unbound variable %s" x))
  | EBin (op, a, b) ->
      let ta = check_expr sigs env a in
      let tb = check_expr sigs env b in
      check_bop op ta tb
  | EUn (op, a) ->
      let ta = check_expr sigs env a in
      (match op with
       | Neg ->
           if ta <> TInt then
             failwith "unary - requires int";
           TInt
       | Not ->
           if ta <> TBool then
             failwith "unary ! requires boolean";
           TBool)
  | ECall (f, args) ->
      let (ptys, ret) =
        match Hashtbl.find_opt sigs f with
        | Some s -> s
        | None -> failwith (Printf.sprintf "call to unknown method %s" f)
      in
      let atys = List.map (check_expr sigs env) args in
      if List.length ptys <> List.length atys then
        failwith (Printf.sprintf
          "method %s expects %d arg(s), got %d"
          f (List.length ptys) (List.length atys));
      List.iter2 (fun pt at ->
        if pt <> at then
          failwith (Printf.sprintf
            "method %s: expected arg of type %s, got %s"
            f (string_of_ty pt) (string_of_ty at))
      ) ptys atys;
      ret
  | EPrintln e ->
      let t = check_expr sigs env e in
      (match t with
       | TInt | TBool | TString -> TVoid
       | TVoid ->
           failwith "System.out.println: cannot print a void expression")

and check_bop (op : bop) (ta : ty) (tb : ty) : ty =
  match op with
  | Add ->
      (* int+int -> int; any String+anything-printable -> String *)
      (match ta, tb with
       | TInt, TInt -> TInt
       | TString, TString -> TString
       | TString, TInt | TInt, TString -> TString
       | _ ->
           failwith (Printf.sprintf
             "operator + not supported for (%s, %s)"
             (string_of_ty ta) (string_of_ty tb)))
  | Sub | Mul | Div | Mod ->
      if ta <> TInt || tb <> TInt then
        failwith (Printf.sprintf
          "operator %s requires int operands"
          (string_of_bop op));
      TInt
  | Eq | Neq ->
      if ta <> tb then
        failwith (Printf.sprintf
          "operator %s: operands must have the same type (got %s and %s)"
          (string_of_bop op) (string_of_ty ta) (string_of_ty tb));
      (match ta with
       | TInt | TBool | TString -> TBool
       | TVoid ->
           failwith "cannot compare void values")
  | Lt | Gt | Le | Ge ->
      if ta <> TInt || tb <> TInt then
        failwith (Printf.sprintf
          "operator %s requires int operands"
          (string_of_bop op));
      TBool
  | And | Or ->
      if ta <> TBool || tb <> TBool then
        failwith (Printf.sprintf
          "operator %s requires boolean operands"
          (string_of_bop op));
      TBool

(* Check a statement list in the given (already-pushed) scope. *)
let rec check_stmts sigs env ret_ty stmts =
  List.iter (check_stmt sigs env ret_ty) stmts

and check_stmt sigs env ret_ty s =
  match s with
  | SVarDecl (t, x, init) ->
      (match t with
       | TVoid -> failwith (Printf.sprintf "cannot declare variable %s of type void" x)
       | _ -> ());
      (match init with
       | None -> ()
       | Some e ->
           let te = check_expr sigs env e in
           if te <> t then
             failwith (Printf.sprintf
               "variable %s declared %s but initializer has type %s"
               x (string_of_ty t) (string_of_ty te)));
      declare env x t
  | SAssign (x, e) ->
      let tx = match lookup env x with
        | Some t -> t
        | None -> failwith (Printf.sprintf "assignment to unbound variable %s" x)
      in
      let te = check_expr sigs env e in
      if te <> tx then
        failwith (Printf.sprintf
          "cannot assign %s to variable %s of type %s"
          (string_of_ty te) x (string_of_ty tx))
  | SIf (c, t1, t2) ->
      let tc = check_expr sigs env c in
      if tc <> TBool then
        failwith "if condition must be boolean";
      check_stmt sigs env ret_ty t1;
      (match t2 with
       | None -> ()
       | Some s2 -> check_stmt sigs env ret_ty s2)
  | SWhile (c, body) ->
      let tc = check_expr sigs env c in
      if tc <> TBool then
        failwith "while condition must be boolean";
      check_stmt sigs env ret_ty body
  | SReturn None ->
      if ret_ty <> TVoid then
        failwith (Printf.sprintf
          "return; in a method with return type %s"
          (string_of_ty ret_ty))
  | SReturn (Some e) ->
      let te = check_expr sigs env e in
      if ret_ty = TVoid then
        failwith "cannot return a value from a void method";
      if te <> ret_ty then
        failwith (Printf.sprintf
          "return value type %s does not match declared return type %s"
          (string_of_ty te) (string_of_ty ret_ty))
  | SExpr e ->
      let _ = check_expr sigs env e in ()
  | SBlock ss ->
      let env' = push_scope env in
      check_stmts sigs env' ret_ty ss

let check_method (sigs : sig_table) (m : method_decl) : unit =
  let env = push_scope [] in
  List.iter (fun p ->
    if p.p_ty = TVoid then
      failwith (Printf.sprintf
        "parameter %s of method %s has type void" p.p_name m.m_name);
    declare env p.p_name p.p_ty
  ) m.m_params;
  check_stmts sigs env m.m_ret m.m_body

let check (prog : program) : unit =
  let sigs = build_sigs prog in
  List.iter (check_method sigs) prog.c_methods;
  (* Sanity: require a main method. *)
  let has_main =
    List.exists (fun (m : method_decl) -> m.m_is_main) prog.c_methods
  in
  if not has_main then
    failwith "class has no main method"
