(* Abstract syntax tree for the supported Java subset.

   Subset supported:
     - A single top-level class with static methods.
     - Types: int, boolean, String, void (return type only).
     - Statements: local var decl, assignment, if/else, while, return, block,
                   expression statement (used for method-call side effects).
     - Expressions: int/bool/string literals, variables, binary arithmetic
                    (+ - * / %), comparison (== != < > <= >=), logical
                    (&& || !), unary minus, method call.
     - Built-in: System.out.println(...) (int, bool, or String).
*)

type ty =
  | TInt
  | TBool
  | TString
  | TVoid

type bop =
  | Add | Sub | Mul | Div | Mod
  | Eq | Neq | Lt | Gt | Le | Ge
  | And | Or

type uop =
  | Neg    (* unary -  *)
  | Not    (* logical ! *)

type expr =
  | EInt of int
  | EBool of bool
  | EString of string
  | EVar of string
  | EBin of bop * expr * expr
  | EUn of uop * expr
  | ECall of string * expr list                 (* call to static method in this class *)
  | EPrintln of expr                             (* System.out.println(e) — desugared here *)

type stmt =
  | SVarDecl of ty * string * expr option
  | SAssign of string * expr
  | SIf of expr * stmt * stmt option
  | SWhile of expr * stmt
  | SReturn of expr option
  | SExpr of expr
  | SBlock of stmt list

type param = { p_ty : ty; p_name : string }

type method_decl = {
  m_name : string;
  m_ret : ty;
  m_params : param list;
  m_body : stmt list;
  m_is_main : bool;   (* true for public static void main(String[] args) *)
}

type class_decl = {
  c_name : string;
  c_methods : method_decl list;
}

type program = class_decl

(* ---------- Pretty-printers (useful for debugging) ---------- *)

let string_of_ty = function
  | TInt -> "int" | TBool -> "boolean" | TString -> "String" | TVoid -> "void"

let string_of_bop = function
  | Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Mod -> "%"
  | Eq -> "==" | Neq -> "!=" | Lt -> "<" | Gt -> ">" | Le -> "<=" | Ge -> ">="
  | And -> "&&" | Or -> "||"

let string_of_uop = function Neg -> "-" | Not -> "!"

let rec string_of_expr = function
  | EInt n -> string_of_int n
  | EBool b -> if b then "true" else "false"
  | EString s -> Printf.sprintf "%S" s
  | EVar v -> v
  | EBin (op, a, b) ->
      Printf.sprintf "(%s %s %s)" (string_of_expr a) (string_of_bop op) (string_of_expr b)
  | EUn (op, a) -> Printf.sprintf "(%s%s)" (string_of_uop op) (string_of_expr a)
  | ECall (f, args) ->
      Printf.sprintf "%s(%s)" f
        (String.concat ", " (List.map string_of_expr args))
  | EPrintln e -> Printf.sprintf "println(%s)" (string_of_expr e)
