(* Stack-based VM instruction set for the Java subset.

   All operands are ints indexing into arrays or small immediates. Jump
   targets are absolute instruction indices within a method's code array.
   Each method has its own code array and its own local-slot namespace. *)

type instr =
  (* Constants *)
  | PUSH_INT of int
  | PUSH_BOOL of bool
  | PUSH_STR of string
  (* Stack *)
  | POP
  (* Locals: slot i within current frame. Slots 0..n_params-1 hold args. *)
  | LOAD of int
  | STORE of int
  (* Int arithmetic: pop b, pop a, push (a OP b) *)
  | ADD_I | SUB_I | MUL_I | DIV_I | MOD_I
  | NEG_I             (* unary negate int *)
  (* String concat: pop b, pop a, push (toString(a) ^ toString(b)) *)
  | CONCAT
  (* Generic equality (ints, bools, strings): pop b, pop a, push a=b *)
  | EQ | NEQ
  (* Int comparisons: pop b, pop a, push (a OP b) as bool *)
  | LT_I | GT_I | LE_I | GE_I
  (* Bool logic *)
  | NOT
  (* Control flow: jump targets are absolute indices *)
  | JMP of int
  | JMP_IF_FALSE of int
  | JMP_IF_TRUE of int
  (* Call / return *)
  | CALL of string * int     (* method name, arg count *)
  | RET                       (* return top of stack *)
  | RET_VOID                  (* return no value *)
  (* Output: pops one value of the given type *)
  | PRINTLN_I | PRINTLN_B | PRINTLN_S

type method_info = {
  mi_name : string;
  mi_ret : Ast.ty;
  mi_params : Ast.ty list;
  mi_n_locals : int;          (* includes parameters *)
  mi_code : instr array;
  mi_is_main : bool;
}

type program = {
  pr_methods : method_info list;
}

let string_of_instr = function
  | PUSH_INT n -> Printf.sprintf "PUSH_INT %d" n
  | PUSH_BOOL b -> Printf.sprintf "PUSH_BOOL %s" (if b then "true" else "false")
  | PUSH_STR s -> Printf.sprintf "PUSH_STR %S" s
  | POP -> "POP"
  | LOAD i -> Printf.sprintf "LOAD %d" i
  | STORE i -> Printf.sprintf "STORE %d" i
  | ADD_I -> "ADD_I"
  | SUB_I -> "SUB_I"
  | MUL_I -> "MUL_I"
  | DIV_I -> "DIV_I"
  | MOD_I -> "MOD_I"
  | NEG_I -> "NEG_I"
  | CONCAT -> "CONCAT"
  | EQ -> "EQ"
  | NEQ -> "NEQ"
  | LT_I -> "LT_I"
  | GT_I -> "GT_I"
  | LE_I -> "LE_I"
  | GE_I -> "GE_I"
  | NOT -> "NOT"
  | JMP t -> Printf.sprintf "JMP %d" t
  | JMP_IF_FALSE t -> Printf.sprintf "JMP_IF_FALSE %d" t
  | JMP_IF_TRUE t -> Printf.sprintf "JMP_IF_TRUE %d" t
  | CALL (f, n) -> Printf.sprintf "CALL %s %d" f n
  | RET -> "RET"
  | RET_VOID -> "RET_VOID"
  | PRINTLN_I -> "PRINTLN_I"
  | PRINTLN_B -> "PRINTLN_B"
  | PRINTLN_S -> "PRINTLN_S"

let dump_method (m : method_info) : string =
  let buf = Buffer.create 256 in
  Buffer.add_string buf
    (Printf.sprintf "method %s : %s (%d param(s), %d local(s))%s\n"
       m.mi_name
       (Ast.string_of_ty m.mi_ret)
       (List.length m.mi_params)
       m.mi_n_locals
       (if m.mi_is_main then " [main]" else ""));
  Array.iteri (fun i ins ->
    Buffer.add_string buf (Printf.sprintf "  %4d: %s\n" i (string_of_instr ins))
  ) m.mi_code;
  Buffer.contents buf

let dump_program (p : program) : string =
  let buf = Buffer.create 1024 in
  List.iter (fun m -> Buffer.add_string buf (dump_method m)) p.pr_methods;
  Buffer.contents buf
