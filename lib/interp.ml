(* Tree-walking interpreter for the type-checked Java subset.

   The runtime environment is a list of mutable scope frames; assignment
   updates the innermost frame in which the name is bound. [return] is
   implemented by raising [Return v], which is caught at method-call
   boundaries. *)

open Ast

type value =
  | VInt of int
  | VBool of bool
  | VString of string
  | VUnit

type frame = (string, value) Hashtbl.t
type rt_env = frame list

exception Return of value

let new_frame () : frame = Hashtbl.create 8

let push_frame (env : rt_env) : rt_env = new_frame () :: env

let rec rt_lookup (env : rt_env) (x : string) : value =
  match env with
  | [] -> failwith (Printf.sprintf "runtime: unbound variable %s" x)
  | f :: rest ->
      (match Hashtbl.find_opt f x with
       | Some v -> v
       | None -> rt_lookup rest x)

let rec rt_assign (env : rt_env) (x : string) (v : value) : unit =
  match env with
  | [] -> failwith (Printf.sprintf "runtime: assignment to unbound variable %s" x)
  | f :: rest ->
      if Hashtbl.mem f x then Hashtbl.replace f x v
      else rt_assign rest x v

let rt_declare (env : rt_env) (x : string) (v : value) : unit =
  match env with
  | [] -> failwith "internal: declare in empty runtime env"
  | f :: _ -> Hashtbl.replace f x v

let string_of_value = function
  | VInt n -> string_of_int n
  | VBool b -> if b then "true" else "false"
  | VString s -> s
  | VUnit -> "<void>"

let default_value = function
  | TInt -> VInt 0
  | TBool -> VBool false
  | TString -> VString ""
  | TVoid -> VUnit

(* Method lookup table built once per run. *)
type method_table = (string, method_decl) Hashtbl.t

let build_methods (prog : program) : method_table =
  let t = Hashtbl.create 8 in
  List.iter (fun (m : method_decl) ->
    Hashtbl.replace t m.m_name m
  ) prog.c_methods;
  t

let rec eval_expr (mt : method_table) (env : rt_env) (e : expr) : value =
  match e with
  | EInt n -> VInt n
  | EBool b -> VBool b
  | EString s -> VString s
  | EVar x -> rt_lookup env x
  | EBin (op, a, b) -> eval_bop mt env op a b
  | EUn (Neg, a) ->
      (match eval_expr mt env a with
       | VInt n -> VInt (-n)
       | _ -> failwith "runtime: unary - on non-int")
  | EUn (Not, a) ->
      (match eval_expr mt env a with
       | VBool b -> VBool (not b)
       | _ -> failwith "runtime: unary ! on non-bool")
  | ECall (f, args) ->
      let vs = List.map (eval_expr mt env) args in
      call_method mt f vs
  | EPrintln e ->
      let v = eval_expr mt env e in
      print_endline (string_of_value v);
      VUnit

and eval_bop mt env op a b =
  match op with
  | And ->
      (match eval_expr mt env a with
       | VBool false -> VBool false
       | VBool true -> eval_expr mt env b
       | _ -> failwith "runtime: && on non-bool")
  | Or ->
      (match eval_expr mt env a with
       | VBool true -> VBool true
       | VBool false -> eval_expr mt env b
       | _ -> failwith "runtime: || on non-bool")
  | _ ->
      let va = eval_expr mt env a in
      let vb = eval_expr mt env b in
      apply_bop op va vb

and apply_bop op va vb =
  match op, va, vb with
  | Add, VInt x, VInt y -> VInt (x + y)
  | Add, VString x, VString y -> VString (x ^ y)
  | Add, VString x, VInt y -> VString (x ^ string_of_int y)
  | Add, VInt x, VString y -> VString (string_of_int x ^ y)
  | Add, VString x, VBool y -> VString (x ^ (if y then "true" else "false"))
  | Add, VBool x, VString y -> VString ((if x then "true" else "false") ^ y)
  | Sub, VInt x, VInt y -> VInt (x - y)
  | Mul, VInt x, VInt y -> VInt (x * y)
  | Div, VInt _, VInt 0 -> failwith "division by zero"
  | Div, VInt x, VInt y -> VInt (x / y)
  | Mod, VInt _, VInt 0 -> failwith "division by zero"
  | Mod, VInt x, VInt y -> VInt (x mod y)
  | Eq, VInt x, VInt y -> VBool (x = y)
  | Eq, VBool x, VBool y -> VBool (x = y)
  | Eq, VString x, VString y -> VBool (x = y)
  | Neq, VInt x, VInt y -> VBool (x <> y)
  | Neq, VBool x, VBool y -> VBool (x <> y)
  | Neq, VString x, VString y -> VBool (x <> y)
  | Lt, VInt x, VInt y -> VBool (x < y)
  | Gt, VInt x, VInt y -> VBool (x > y)
  | Le, VInt x, VInt y -> VBool (x <= y)
  | Ge, VInt x, VInt y -> VBool (x >= y)
  | _ ->
      failwith (Printf.sprintf
        "runtime: type mismatch in operator %s"
        (string_of_bop op))

and call_method (mt : method_table) (f : string) (args : value list) : value =
  let m =
    match Hashtbl.find_opt mt f with
    | Some m -> m
    | None -> failwith (Printf.sprintf "runtime: unknown method %s" f)
  in
  if List.length m.m_params <> List.length args then
    failwith (Printf.sprintf
      "runtime: method %s arity mismatch" f);
  let env = push_frame [] in
  List.iter2 (fun p v -> rt_declare env p.p_name v) m.m_params args;
  try
    exec_stmts mt env m.m_body;
    (* fell off the end; must be void *)
    VUnit
  with Return v -> v

and exec_stmts mt env stmts =
  List.iter (exec_stmt mt env) stmts

and exec_stmt mt env s =
  match s with
  | SVarDecl (t, x, init) ->
      let v =
        match init with
        | None -> default_value t
        | Some e -> eval_expr mt env e
      in
      rt_declare env x v
  | SAssign (x, e) ->
      let v = eval_expr mt env e in
      rt_assign env x v
  | SIf (c, t1, t2) ->
      (match eval_expr mt env c with
       | VBool true -> exec_stmt mt env t1
       | VBool false ->
           (match t2 with
            | None -> ()
            | Some s2 -> exec_stmt mt env s2)
       | _ -> failwith "runtime: if condition not boolean")
  | SWhile (c, body) ->
      let rec loop () =
        match eval_expr mt env c with
        | VBool true -> exec_stmt mt env body; loop ()
        | VBool false -> ()
        | _ -> failwith "runtime: while condition not boolean"
      in
      loop ()
  | SReturn None -> raise (Return VUnit)
  | SReturn (Some e) ->
      let v = eval_expr mt env e in
      raise (Return v)
  | SExpr e ->
      let _ = eval_expr mt env e in ()
  | SBlock ss ->
      let env' = push_frame env in
      exec_stmts mt env' ss

let run (prog : program) : unit =
  let mt = build_methods prog in
  let main_opt =
    List.find_opt (fun (m : method_decl) -> m.m_is_main) prog.c_methods
  in
  match main_opt with
  | None -> failwith "no main method"
  | Some m ->
      let env = push_frame [] in
      (* main takes String[] args; we don't model arrays, so skip binding. *)
      (try exec_stmts mt env m.m_body
       with Return _ -> ())
