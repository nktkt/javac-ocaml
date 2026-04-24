(* Hand-written lexer for a Java subset.

   Public API:
     val tokenize : string -> Token.located list

   Returns the full token stream, ending with an EOF located token. *)

type state = {
  src : string;
  len : int;
  mutable pos : int;
  mutable line : int;
  mutable col : int;
}

let make_state s = { src = s; len = String.length s; pos = 0; line = 1; col = 1 }

let peek st =
  if st.pos >= st.len then None else Some st.src.[st.pos]

let peek2 st =
  if st.pos + 1 >= st.len then None else Some st.src.[st.pos + 1]

(* Advance one character, updating line/col. *)
let advance st =
  if st.pos < st.len then begin
    let c = st.src.[st.pos] in
    st.pos <- st.pos + 1;
    if c = '\n' then begin
      st.line <- st.line + 1;
      st.col <- 1
    end else
      st.col <- st.col + 1
  end

let fail_at st msg =
  failwith (Printf.sprintf "Lexer error at %d:%d: %s" st.line st.col msg)

let is_digit c = c >= '0' && c <= '9'
let is_alpha c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_alnum c = is_alpha c || is_digit c

(* Skip whitespace and both comment forms. Returns when positioned on a
   significant character (or at EOF). *)
let rec skip_trivia st =
  match peek st with
  | None -> ()
  | Some (' ' | '\t' | '\n' | '\r') -> advance st; skip_trivia st
  | Some '/' ->
      (match peek2 st with
       | Some '/' ->
           (* line comment: consume until newline or EOF *)
           advance st; advance st;
           let rec loop () =
             match peek st with
             | None -> ()
             | Some '\n' -> advance st
             | Some _ -> advance st; loop ()
           in
           loop ();
           skip_trivia st
       | Some '*' ->
           (* block comment: consume until "*/" *)
           let start_line = st.line and start_col = st.col in
           advance st; advance st;
           let rec loop () =
             match peek st with
             | None ->
                 failwith (Printf.sprintf
                   "Lexer error at %d:%d: unterminated block comment"
                   start_line start_col)
             | Some '*' when peek2 st = Some '/' ->
                 advance st; advance st
             | Some _ -> advance st; loop ()
           in
           loop ();
           skip_trivia st
       | _ -> ())
  | Some _ -> ()

let keyword_of_ident = function
  | "class"   -> Some Token.K_CLASS
  | "static"  -> Some Token.K_STATIC
  | "void"    -> Some Token.K_VOID
  | "int"     -> Some Token.K_INT
  | "boolean" -> Some Token.K_BOOLEAN
  | "String"  -> Some Token.K_STRING
  | "if"      -> Some Token.K_IF
  | "else"    -> Some Token.K_ELSE
  | "while"   -> Some Token.K_WHILE
  | "for"     -> Some Token.K_FOR
  | "return"  -> Some Token.K_RETURN
  | "public"  -> Some Token.K_PUBLIC
  | "new"     -> Some Token.K_NEW
  | "true"    -> Some Token.TRUE
  | "false"   -> Some Token.FALSE
  | _ -> None

let lex_number st =
  let buf = Buffer.create 8 in
  let rec loop () =
    match peek st with
    | Some c when is_digit c -> Buffer.add_char buf c; advance st; loop ()
    | _ -> ()
  in
  loop ();
  let s = Buffer.contents buf in
  try Token.INT (int_of_string s)
  with _ -> fail_at st (Printf.sprintf "invalid integer literal %S" s)

let lex_ident st =
  let buf = Buffer.create 8 in
  let rec loop () =
    match peek st with
    | Some c when is_alnum c -> Buffer.add_char buf c; advance st; loop ()
    | _ -> ()
  in
  loop ();
  let s = Buffer.contents buf in
  match keyword_of_ident s with
  | Some k -> k
  | None -> Token.IDENT s

let lex_string st =
  (* Position is at the opening '"'. *)
  let start_line = st.line and start_col = st.col in
  advance st; (* consume opening quote *)
  let buf = Buffer.create 16 in
  let rec loop () =
    match peek st with
    | None ->
        failwith (Printf.sprintf
          "Lexer error at %d:%d: unterminated string literal"
          start_line start_col)
    | Some '"' -> advance st
    | Some '\\' ->
        advance st;
        (match peek st with
         | None ->
             failwith (Printf.sprintf
               "Lexer error at %d:%d: unterminated string literal"
               start_line start_col)
         | Some 'n'  -> Buffer.add_char buf '\n'; advance st; loop ()
         | Some 't'  -> Buffer.add_char buf '\t'; advance st; loop ()
         | Some '\\' -> Buffer.add_char buf '\\'; advance st; loop ()
         | Some '"'  -> Buffer.add_char buf '"';  advance st; loop ()
         | Some c ->
             failwith (Printf.sprintf
               "Lexer error at %d:%d: unknown escape sequence \\%c"
               st.line st.col c))
    | Some c -> Buffer.add_char buf c; advance st; loop ()
  in
  loop ();
  Token.STRING (Buffer.contents buf)

(* Lex a single token at the current position (after trivia already skipped).
   Returns None at EOF. *)
let next_token st =
  skip_trivia st;
  let line = st.line and col = st.col in
  match peek st with
  | None -> { Token.tok = Token.EOF; line; col }
  | Some c ->
      let tok =
        match c with
        | '0'..'9' -> lex_number st
        | 'A'..'Z' | 'a'..'z' | '_' -> lex_ident st
        | '"' -> lex_string st
        | '{' -> advance st; Token.LBRACE
        | '}' -> advance st; Token.RBRACE
        | '(' -> advance st; Token.LPAREN
        | ')' -> advance st; Token.RPAREN
        | '[' -> advance st; Token.LBRACK
        | ']' -> advance st; Token.RBRACK
        | ';' -> advance st; Token.SEMI
        | ',' -> advance st; Token.COMMA
        | '.' -> advance st; Token.DOT
        | '+' -> advance st; Token.PLUS
        | '-' -> advance st; Token.MINUS
        | '*' -> advance st; Token.STAR
        | '/' -> advance st; Token.SLASH
        | '%' -> advance st; Token.PERCENT
        | '=' ->
            advance st;
            (match peek st with
             | Some '=' -> advance st; Token.EQ
             | _ -> Token.ASSIGN)
        | '!' ->
            advance st;
            (match peek st with
             | Some '=' -> advance st; Token.NEQ
             | _ -> Token.NOT)
        | '<' ->
            advance st;
            (match peek st with
             | Some '=' -> advance st; Token.LE
             | _ -> Token.LT)
        | '>' ->
            advance st;
            (match peek st with
             | Some '=' -> advance st; Token.GE
             | _ -> Token.GT)
        | '&' ->
            advance st;
            (match peek st with
             | Some '&' -> advance st; Token.AND
             | _ -> fail_at st "expected '&&'")
        | '|' ->
            advance st;
            (match peek st with
             | Some '|' -> advance st; Token.OR
             | _ -> fail_at st "expected '||'")
        | c ->
            fail_at st (Printf.sprintf "unexpected character %C" c)
      in
      { Token.tok; line; col }

let tokenize (src : string) : Token.located list =
  let st = make_state src in
  let rec loop acc =
    let lt = next_token st in
    match lt.tok with
    | Token.EOF -> List.rev (lt :: acc)
    | _ -> loop (lt :: acc)
  in
  loop []
