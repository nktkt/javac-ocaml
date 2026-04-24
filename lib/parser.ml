(* Hand-written recursive-descent parser for a Java subset.
   Consumes a [Token.located list] and produces an [Ast.program].
   On syntax error, raises [Failure] with a "line:col" position in the message. *)

open Ast

type state = { mutable toks : Token.located list }

(* ---------- small helpers ---------- *)

let peek (s : state) : Token.located =
  match s.toks with
  | [] -> failwith "parse error: unexpected end of input"
  | lt :: _ -> lt

let peek2 (s : state) : Token.located option =
  match s.toks with
  | _ :: second :: _ -> Some second
  | _ -> None

let advance (s : state) : unit =
  match s.toks with
  | [] -> failwith "parse error: unexpected end of input"
  | _ :: rest -> s.toks <- rest

let perror (lt : Token.located) (msg : string) : 'a =
  failwith
    (Printf.sprintf "parse error at %d:%d: %s (got %s)" lt.line lt.col msg
       (Token.string_of_tok lt.tok))

let expect (s : state) (t : Token.t) : unit =
  let lt = peek s in
  if lt.tok = t then advance s
  else
    failwith
      (Printf.sprintf "parse error at %d:%d: expected %s, got %s" lt.line lt.col
         (Token.string_of_tok t) (Token.string_of_tok lt.tok))

let expect_ident (s : state) : string =
  let lt = peek s in
  match lt.tok with
  | Token.IDENT name ->
      advance s;
      name
  | _ -> perror lt "expected identifier"

let accept (s : state) (t : Token.t) : bool =
  let lt = peek s in
  if lt.tok = t then (
    advance s;
    true)
  else false

(* ---------- types ---------- *)

let parse_ty (s : state) : ty =
  let lt = peek s in
  match lt.tok with
  | Token.K_INT -> advance s; TInt
  | Token.K_BOOLEAN -> advance s; TBool
  | Token.K_STRING -> advance s; TString
  | _ -> perror lt "expected type (int|boolean|String)"

let parse_return_ty (s : state) : ty =
  let lt = peek s in
  match lt.tok with
  | Token.K_VOID -> advance s; TVoid
  | _ -> parse_ty s

let is_ty_start (tok : Token.t) : bool =
  match tok with
  | Token.K_INT | Token.K_BOOLEAN | Token.K_STRING -> true
  | _ -> false

(* ---------- expressions (precedence climbing via descent) ---------- *)

let rec parse_expr (s : state) : expr = parse_or s

and parse_or (s : state) : expr =
  let lhs = ref (parse_and s) in
  while (peek s).tok = Token.OR do
    advance s;
    let rhs = parse_and s in
    lhs := EBin (Or, !lhs, rhs)
  done;
  !lhs

and parse_and (s : state) : expr =
  let lhs = ref (parse_eq s) in
  while (peek s).tok = Token.AND do
    advance s;
    let rhs = parse_eq s in
    lhs := EBin (And, !lhs, rhs)
  done;
  !lhs

and parse_eq (s : state) : expr =
  let lhs = ref (parse_rel s) in
  let rec loop () =
    match (peek s).tok with
    | Token.EQ ->
        advance s;
        let rhs = parse_rel s in
        lhs := EBin (Eq, !lhs, rhs);
        loop ()
    | Token.NEQ ->
        advance s;
        let rhs = parse_rel s in
        lhs := EBin (Neq, !lhs, rhs);
        loop ()
    | _ -> ()
  in
  loop ();
  !lhs

and parse_rel (s : state) : expr =
  let lhs = ref (parse_add s) in
  let rec loop () =
    match (peek s).tok with
    | Token.LT ->
        advance s; let rhs = parse_add s in lhs := EBin (Lt, !lhs, rhs); loop ()
    | Token.GT ->
        advance s; let rhs = parse_add s in lhs := EBin (Gt, !lhs, rhs); loop ()
    | Token.LE ->
        advance s; let rhs = parse_add s in lhs := EBin (Le, !lhs, rhs); loop ()
    | Token.GE ->
        advance s; let rhs = parse_add s in lhs := EBin (Ge, !lhs, rhs); loop ()
    | _ -> ()
  in
  loop ();
  !lhs

and parse_add (s : state) : expr =
  let lhs = ref (parse_mul s) in
  let rec loop () =
    match (peek s).tok with
    | Token.PLUS ->
        advance s; let rhs = parse_mul s in lhs := EBin (Add, !lhs, rhs); loop ()
    | Token.MINUS ->
        advance s; let rhs = parse_mul s in lhs := EBin (Sub, !lhs, rhs); loop ()
    | _ -> ()
  in
  loop ();
  !lhs

and parse_mul (s : state) : expr =
  let lhs = ref (parse_unary s) in
  let rec loop () =
    match (peek s).tok with
    | Token.STAR ->
        advance s; let rhs = parse_unary s in lhs := EBin (Mul, !lhs, rhs); loop ()
    | Token.SLASH ->
        advance s; let rhs = parse_unary s in lhs := EBin (Div, !lhs, rhs); loop ()
    | Token.PERCENT ->
        advance s; let rhs = parse_unary s in lhs := EBin (Mod, !lhs, rhs); loop ()
    | _ -> ()
  in
  loop ();
  !lhs

and parse_unary (s : state) : expr =
  match (peek s).tok with
  | Token.MINUS -> advance s; EUn (Neg, parse_unary s)
  | Token.NOT -> advance s; EUn (Not, parse_unary s)
  | _ -> parse_primary s

and parse_primary (s : state) : expr =
  let lt = peek s in
  match lt.tok with
  | Token.INT n -> advance s; EInt n
  | Token.STRING str -> advance s; EString str
  | Token.TRUE -> advance s; EBool true
  | Token.FALSE -> advance s; EBool false
  | Token.LPAREN ->
      advance s;
      let e = parse_expr s in
      expect s Token.RPAREN;
      e
  | Token.IDENT name ->
      (* Could be: variable, call, or System.out.println(...). *)
      if name = "System" then parse_println s
      else (
        advance s;
        match (peek s).tok with
        | Token.LPAREN ->
            advance s;
            let args =
              if (peek s).tok = Token.RPAREN then []
              else parse_args s
            in
            expect s Token.RPAREN;
            ECall (name, args)
        | _ -> EVar name)
  | _ -> perror lt "expected expression"

and parse_println (s : state) : expr =
  (* We're sitting on IDENT "System".  Consume System . out . println ( expr ). *)
  let lt = peek s in
  (match lt.tok with
   | Token.IDENT "System" -> advance s
   | _ -> perror lt "expected 'System'");
  expect s Token.DOT;
  let lt2 = peek s in
  (match lt2.tok with
   | Token.IDENT "out" -> advance s
   | _ -> perror lt2 "expected 'out'");
  expect s Token.DOT;
  let lt3 = peek s in
  (match lt3.tok with
   | Token.IDENT "println" -> advance s
   | _ -> perror lt3 "expected 'println'");
  expect s Token.LPAREN;
  let e = parse_expr s in
  expect s Token.RPAREN;
  EPrintln e

and parse_args (s : state) : expr list =
  let first = parse_expr s in
  let rec more acc =
    if (peek s).tok = Token.COMMA then (
      advance s;
      let e = parse_expr s in
      more (e :: acc))
    else List.rev acc
  in
  first :: more []

(* ---------- statements ---------- *)

(* Parse an assignment without consuming the trailing semicolon.
   Used inside for-loop step.  Expects IDENT "=" expr. *)
let parse_assign_no_semi (s : state) : stmt =
  let name = expect_ident s in
  expect s Token.ASSIGN;
  let e = parse_expr s in
  SAssign (name, e)

let rec parse_stmt (s : state) : stmt =
  let lt = peek s in
  match lt.tok with
  | Token.LBRACE -> parse_block s
  | Token.K_IF -> parse_if s
  | Token.K_WHILE -> parse_while s
  | Token.K_FOR -> parse_for s
  | Token.K_RETURN -> parse_return s
  | t when is_ty_start t -> parse_var_decl s
  | Token.IDENT name ->
      (* Could be assignment "x = ..." or an expression-statement (call). *)
      if name <> "System" then
        match peek2 s with
        | Some { tok = Token.ASSIGN; _ } ->
            advance s;
            (* consumed IDENT *)
            expect s Token.ASSIGN;
            let e = parse_expr s in
            expect s Token.SEMI;
            SAssign (name, e)
        | _ -> parse_expr_stmt s
      else parse_expr_stmt s
  | _ -> parse_expr_stmt s

and parse_block (s : state) : stmt =
  expect s Token.LBRACE;
  let stmts = ref [] in
  while (peek s).tok <> Token.RBRACE do
    stmts := parse_stmt s :: !stmts
  done;
  expect s Token.RBRACE;
  SBlock (List.rev !stmts)

and parse_if (s : state) : stmt =
  expect s Token.K_IF;
  expect s Token.LPAREN;
  let cond = parse_expr s in
  expect s Token.RPAREN;
  let then_br = parse_stmt s in
  let else_br =
    if (peek s).tok = Token.K_ELSE then (
      advance s;
      Some (parse_stmt s))
    else None
  in
  SIf (cond, then_br, else_br)

and parse_while (s : state) : stmt =
  expect s Token.K_WHILE;
  expect s Token.LPAREN;
  let cond = parse_expr s in
  expect s Token.RPAREN;
  let body = parse_stmt s in
  SWhile (cond, body)

and parse_for (s : state) : stmt =
  expect s Token.K_FOR;
  expect s Token.LPAREN;
  (* init: varDecl | assign ";" | ";" *)
  let init : stmt option =
    let lt = peek s in
    if lt.tok = Token.SEMI then (
      advance s;
      None)
    else if is_ty_start lt.tok then Some (parse_var_decl s)
    else
      (* assignment "IDENT = expr ;" *)
      let a = parse_assign_no_semi s in
      expect s Token.SEMI;
      Some a
  in
  (* cond: expr? ; *)
  let cond =
    if (peek s).tok = Token.SEMI then EBool true else parse_expr s
  in
  expect s Token.SEMI;
  (* step: assignNoSemi? *)
  let step : stmt option =
    if (peek s).tok = Token.RPAREN then None
    else Some (parse_assign_no_semi s)
  in
  expect s Token.RPAREN;
  let body = parse_stmt s in
  let body_with_step =
    match step with
    | None -> SBlock [ body ]
    | Some st -> SBlock [ body; st ]
  in
  let loop = SWhile (cond, body_with_step) in
  match init with
  | None -> SBlock [ loop ]
  | Some i -> SBlock [ i; loop ]

and parse_return (s : state) : stmt =
  expect s Token.K_RETURN;
  if (peek s).tok = Token.SEMI then (
    advance s;
    SReturn None)
  else
    let e = parse_expr s in
    expect s Token.SEMI;
    SReturn (Some e)

and parse_var_decl (s : state) : stmt =
  let t = parse_ty s in
  let name = expect_ident s in
  let init =
    if (peek s).tok = Token.ASSIGN then (
      advance s;
      Some (parse_expr s))
    else None
  in
  expect s Token.SEMI;
  SVarDecl (t, name, init)

and parse_expr_stmt (s : state) : stmt =
  let start = peek s in
  let e = parse_expr s in
  expect s Token.SEMI;
  match e with
  | ECall _ | EPrintln _ -> SExpr e
  | _ ->
      perror start
        "expression statement must be a method call (e.g. f(...) or \
         System.out.println(...))"

(* ---------- methods & class ---------- *)

let parse_params (s : state) : param list =
  if (peek s).tok = Token.RPAREN then []
  else
    let first_ty = parse_ty s in
    let first_name = expect_ident s in
    let rec more acc =
      if (peek s).tok = Token.COMMA then (
        advance s;
        let ty = parse_ty s in
        let name = expect_ident s in
        more ({ p_ty = ty; p_name = name } :: acc))
      else List.rev acc
    in
    { p_ty = first_ty; p_name = first_name } :: more []

let parse_block_stmts (s : state) : stmt list =
  match parse_block s with
  | SBlock ss -> ss
  | _ -> assert false

let parse_method (s : state) : method_decl =
  (* ("public")? "static" returnType IDENT ... *)
  let _is_public = accept s Token.K_PUBLIC in
  expect s Token.K_STATIC;
  let ret = parse_return_ty s in
  let name = expect_ident s in
  expect s Token.LPAREN;
  (* Detect main: name = "main", params look like "String [ ] IDENT". *)
  let is_main_params =
    name = "main" && ret = TVoid
    &&
    match (peek s).tok with
    | Token.K_STRING -> true
    | _ -> false
  in
  if is_main_params then (
    (* Consume "String [ ] IDENT". *)
    expect s Token.K_STRING;
    expect s Token.LBRACK;
    expect s Token.RBRACK;
    let args_name = expect_ident s in
    expect s Token.RPAREN;
    let body = parse_block_stmts s in
    {
      m_name = name;
      m_ret = TVoid;
      m_params = [ { p_ty = TString; p_name = args_name } ];
      m_body = body;
      m_is_main = true;
    })
  else
    let params = parse_params s in
    expect s Token.RPAREN;
    let body = parse_block_stmts s in
    {
      m_name = name;
      m_ret = ret;
      m_params = params;
      m_body = body;
      m_is_main = false;
    }

let parse_class (s : state) : class_decl =
  expect s Token.K_CLASS;
  let name = expect_ident s in
  expect s Token.LBRACE;
  let methods = ref [] in
  while (peek s).tok <> Token.RBRACE do
    methods := parse_method s :: !methods
  done;
  expect s Token.RBRACE;
  { c_name = name; c_methods = List.rev !methods }

(* ---------- entry point ---------- *)

let parse (toks : Token.located list) : program =
  let s = { toks } in
  let cls = parse_class s in
  (match (peek s).tok with
   | Token.EOF -> ()
   | _ ->
       let lt = peek s in
       perror lt "expected end of input after class body");
  cls
