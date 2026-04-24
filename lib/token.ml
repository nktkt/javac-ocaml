(* Token types produced by the lexer, consumed by the parser. *)

type t =
  (* Literals *)
  | INT of int
  | STRING of string
  | TRUE
  | FALSE
  | IDENT of string
  (* Keywords *)
  | K_CLASS
  | K_STATIC
  | K_VOID
  | K_INT
  | K_BOOLEAN
  | K_STRING   (* the identifier "String" — we treat it as a keyword-ish type *)
  | K_IF
  | K_ELSE
  | K_WHILE
  | K_FOR
  | K_RETURN
  | K_PUBLIC
  | K_NEW
  (* Punctuation *)
  | LBRACE   (* { *)
  | RBRACE   (* } *)
  | LPAREN   (* ( *)
  | RPAREN   (* ) *)
  | LBRACK   (* [ *)
  | RBRACK   (* ] *)
  | SEMI     (* ; *)
  | COMMA    (* , *)
  | DOT      (* . *)
  | ASSIGN   (* = *)
  (* Operators *)
  | PLUS | MINUS | STAR | SLASH | PERCENT
  | EQ | NEQ | LT | GT | LE | GE
  | AND | OR | NOT
  (* End of input *)
  | EOF

(* A token with its source position (line, column) for error reporting. *)
type located = { tok : t; line : int; col : int }

let string_of_tok = function
  | INT n -> Printf.sprintf "INT(%d)" n
  | STRING s -> Printf.sprintf "STRING(%S)" s
  | TRUE -> "TRUE"
  | FALSE -> "FALSE"
  | IDENT s -> Printf.sprintf "IDENT(%s)" s
  | K_CLASS -> "class" | K_STATIC -> "static" | K_VOID -> "void"
  | K_INT -> "int" | K_BOOLEAN -> "boolean" | K_STRING -> "String"
  | K_IF -> "if" | K_ELSE -> "else" | K_WHILE -> "while" | K_FOR -> "for"
  | K_RETURN -> "return" | K_PUBLIC -> "public" | K_NEW -> "new"
  | LBRACE -> "{" | RBRACE -> "}" | LPAREN -> "(" | RPAREN -> ")"
  | LBRACK -> "[" | RBRACK -> "]"
  | SEMI -> ";" | COMMA -> "," | DOT -> "." | ASSIGN -> "="
  | PLUS -> "+" | MINUS -> "-" | STAR -> "*" | SLASH -> "/" | PERCENT -> "%"
  | EQ -> "==" | NEQ -> "!=" | LT -> "<" | GT -> ">" | LE -> "<=" | GE -> ">="
  | AND -> "&&" | OR -> "||" | NOT -> "!"
  | EOF -> "EOF"
