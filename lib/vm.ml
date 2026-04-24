(* Stack-VM executor.

   Finds the main method (mi_is_main = true) and runs it. A frame owns its
   locals array, its pc, and its operand stack (modeled as a list, head =
   top-of-stack). CALL pops args from the caller's stack, creates a new
   frame, runs it to completion, and pushes the return value back onto the
   caller's stack (for non-void callees). *)

open Bytecode

type value =
  | VInt of int
  | VBool of bool
  | VString of string

type frame = {
  mutable pc : int;
  locals : value array;
  mutable stack : value list;
  code : instr array;
}

(* toString used by CONCAT; matches Interp.string_of_value for the
   printable variants. *)
let string_of_value = function
  | VInt n -> string_of_int n
  | VBool b -> if b then "true" else "false"
  | VString s -> s

let default_for_ty = function
  | Ast.TInt -> VInt 0
  | Ast.TBool -> VBool false
  | Ast.TString -> VString ""
  | Ast.TVoid -> VInt 0   (* shouldn't be used *)

(* Pop helpers that fail loudly on stack underflow or type mismatch. *)
let pop (f : frame) : value =
  match f.stack with
  | [] -> failwith "vm: stack underflow"
  | v :: rest -> f.stack <- rest; v

let push (f : frame) (v : value) : unit =
  f.stack <- v :: f.stack

let pop_int (f : frame) : int =
  match pop f with
  | VInt n -> n
  | _ -> failwith "vm: expected int on stack"

let pop_bool (f : frame) : bool =
  match pop f with
  | VBool b -> b
  | _ -> failwith "vm: expected bool on stack"

(* Method lookup table built once. *)
type mtable = (string, method_info) Hashtbl.t

let build_mtable (p : program) : mtable =
  let t = Hashtbl.create 8 in
  List.iter (fun (m : method_info) -> Hashtbl.replace t m.mi_name m) p.pr_methods;
  t

(* Build a fresh frame for a call: locals[0..n-1] = args, rest = defaults. *)
let make_frame (m : method_info) (args : value list) : frame =
  let n = m.mi_n_locals in
  let locals = Array.make n (VInt 0) in
  List.iteri (fun i v -> locals.(i) <- v) args;
  (* Other slots start at VInt 0 which is fine — uninitialized slots are
     never read in well-formed code. *)
  { pc = 0; locals; stack = []; code = m.mi_code }

(* [run_method mt m args] executes method [m] with [args] and returns its
   return value (VInt 0 used as a placeholder for void callees — the caller
   is responsible for knowing not to use it). *)
let rec run_method (mt : mtable) (m : method_info) (args : value list)
  : value option =
  let f = make_frame m args in
  let code_len = Array.length f.code in
  let result = ref None in
  let done_ = ref false in
  while not !done_ do
    if f.pc < 0 || f.pc >= code_len then
      failwith "vm: pc out of bounds";
    let ins = f.code.(f.pc) in
    let advance = ref true in
    (match ins with
     | PUSH_INT n -> push f (VInt n)
     | PUSH_BOOL b -> push f (VBool b)
     | PUSH_STR s -> push f (VString s)
     | POP -> ignore (pop f)
     | LOAD i -> push f f.locals.(i)
     | STORE i ->
         let v = pop f in
         f.locals.(i) <- v
     | ADD_I ->
         let b = pop_int f in let a = pop_int f in push f (VInt (a + b))
     | SUB_I ->
         let b = pop_int f in let a = pop_int f in push f (VInt (a - b))
     | MUL_I ->
         let b = pop_int f in let a = pop_int f in push f (VInt (a * b))
     | DIV_I ->
         let b = pop_int f in let a = pop_int f in
         if b = 0 then failwith "division by zero";
         push f (VInt (a / b))
     | MOD_I ->
         let b = pop_int f in let a = pop_int f in
         if b = 0 then failwith "division by zero";
         push f (VInt (a mod b))
     | NEG_I ->
         let a = pop_int f in push f (VInt (-a))
     | CONCAT ->
         let b = pop f in let a = pop f in
         push f (VString (string_of_value a ^ string_of_value b))
     | EQ ->
         let b = pop f in let a = pop f in
         let eq = (match a, b with
           | VInt x, VInt y -> x = y
           | VBool x, VBool y -> x = y
           | VString x, VString y -> x = y
           | _ -> failwith "vm: EQ type mismatch")
         in push f (VBool eq)
     | NEQ ->
         let b = pop f in let a = pop f in
         let neq = (match a, b with
           | VInt x, VInt y -> x <> y
           | VBool x, VBool y -> x <> y
           | VString x, VString y -> x <> y
           | _ -> failwith "vm: NEQ type mismatch")
         in push f (VBool neq)
     | LT_I ->
         let b = pop_int f in let a = pop_int f in push f (VBool (a < b))
     | GT_I ->
         let b = pop_int f in let a = pop_int f in push f (VBool (a > b))
     | LE_I ->
         let b = pop_int f in let a = pop_int f in push f (VBool (a <= b))
     | GE_I ->
         let b = pop_int f in let a = pop_int f in push f (VBool (a >= b))
     | NOT ->
         let v = pop_bool f in push f (VBool (not v))
     | JMP t ->
         f.pc <- t; advance := false
     | JMP_IF_FALSE t ->
         let v = pop_bool f in
         if not v then (f.pc <- t; advance := false)
     | JMP_IF_TRUE t ->
         let v = pop_bool f in
         if v then (f.pc <- t; advance := false)
     | CALL (name, n) ->
         let callee = match Hashtbl.find_opt mt name with
           | Some m -> m
           | None -> failwith (Printf.sprintf "vm: unknown method %s" name)
         in
         (* Pop n args in reverse so list is in call order. *)
         let args = ref [] in
         for _ = 1 to n do
           args := pop f :: !args
         done;
         let ret = run_method mt callee !args in
         (match callee.mi_ret, ret with
          | Ast.TVoid, _ -> ()
          | _, Some v -> push f v
          | _, None ->
              (* Non-void method fell through without returning a value.
                 Match Interp behavior: VUnit -> but we can't push VUnit.
                 Push a type-appropriate default so stack shape is correct. *)
              push f (default_for_ty callee.mi_ret))
     | RET ->
         let v = pop f in
         result := Some v;
         done_ := true;
         advance := false
     | RET_VOID ->
         result := None;
         done_ := true;
         advance := false
     | PRINTLN_I ->
         let n = pop_int f in print_endline (string_of_int n)
     | PRINTLN_B ->
         let b = pop_bool f in print_endline (if b then "true" else "false")
     | PRINTLN_S ->
         let s = (match pop f with
           | VString s -> s
           | _ -> failwith "vm: PRINTLN_S expects string") in
         print_endline s);
    if !advance then f.pc <- f.pc + 1
  done;
  !result

let run (p : program) : unit =
  let mt = build_mtable p in
  let main_opt =
    List.find_opt (fun (m : method_info) -> m.mi_is_main) p.pr_methods
  in
  match main_opt with
  | None -> failwith "no main method"
  | Some m ->
      (* main takes String[] args; we don't model arrays, so pass a dummy
         for slot 0 if it has a parameter. The interpreter likewise does
         not bind the args parameter at all. We pass an empty string. *)
      let args =
        List.map (fun _t -> VString "") m.mi_params
      in
      let _ = run_method mt m args in
      ()
