(* Stand-alone tests for the typechecker and interpreter.

   We hand-build ASTs so tests run regardless of whether the lexer/parser
   are ready yet. Each test either returns normally (pass) or raises
   (fail). [test] prints one line per case and exits non-zero on failure. *)

open Javac_lib
open Ast

let test name f =
  try f (); Printf.printf "ok   %s\n" name
  with e -> Printf.printf "FAIL %s: %s\n" name (Printexc.to_string e); exit 1

let expect_failure name f =
  try
    f ();
    Printf.printf "FAIL %s: expected Failure, got success\n" name;
    exit 1
  with
  | Failure _ -> Printf.printf "ok   %s\n" name
  | e ->
      Printf.printf "FAIL %s: expected Failure, got %s\n"
        name (Printexc.to_string e);
      exit 1

(* --- Helpers for building ASTs --- *)

let mk_main body : method_decl = {
  m_name = "main";
  m_ret = TVoid;
  m_params = [{ p_ty = TString; p_name = "args" }]; (* modeled loosely *)
  m_body = body;
  m_is_main = true;
}

let mk_method ?(params=[]) name ret body : method_decl = {
  m_name = name;
  m_ret = ret;
  m_params = params;
  m_body = body;
  m_is_main = false;
}

let prog_of methods : program = { c_name = "Test"; c_methods = methods }

(* --- tc_ok_1: valid program with a helper method and println --- *)

let tc_ok_1 () =
  let f = mk_method "f" TInt [SReturn (Some (EInt 1))] in
  let main = mk_main [SExpr (EPrintln (ECall ("f", [])))] in
  let p = prog_of [f; main] in
  Typecheck.check p;
  Interp.run p

(* --- tc_fail_1: int x = true; --- *)

let tc_fail_1 () =
  let main = mk_main [SVarDecl (TInt, "x", Some (EBool true))] in
  Typecheck.check (prog_of [main])

(* --- tc_fail_2: comparing int to boolean with == --- *)

let tc_fail_2 () =
  let main = mk_main [
    SVarDecl (TInt, "i", Some (EInt 1));
    SVarDecl (TBool, "b", Some (EBool true));
    SExpr (EBin (Eq, EVar "i", EVar "b"));
  ] in
  Typecheck.check (prog_of [main])

(* --- run_1: compute 1+2*3 and print 7 --- *)

let run_1 () =
  let main = mk_main [
    SExpr (EPrintln (EBin (Add, EInt 1, EBin (Mul, EInt 2, EInt 3))));
  ] in
  let p = prog_of [main] in
  Typecheck.check p;
  Interp.run p

(* --- Extra: while loop, assignment, string concat --- *)

let run_loop () =
  (* int i = 0; int s = 0; while (i < 4) { s = s + i; i = i + 1; }
     println("sum=" + s); *)
  let main = mk_main [
    SVarDecl (TInt, "i", Some (EInt 0));
    SVarDecl (TInt, "s", Some (EInt 0));
    SWhile (
      EBin (Lt, EVar "i", EInt 4),
      SBlock [
        SAssign ("s", EBin (Add, EVar "s", EVar "i"));
        SAssign ("i", EBin (Add, EVar "i", EInt 1));
      ]
    );
    SExpr (EPrintln (EBin (Add, EString "sum=", EVar "s")));
  ] in
  let p = prog_of [main] in
  Typecheck.check p;
  Interp.run p

(* --- Extra: division by zero at runtime --- *)

let run_div_zero () =
  let main = mk_main [
    SExpr (EPrintln (EBin (Div, EInt 1, EInt 0)));
  ] in
  let p = prog_of [main] in
  Typecheck.check p;
  Interp.run p

(* --- Extra: return type mismatch --- *)

let tc_fail_return () =
  let f = mk_method "f" TInt [SReturn (Some (EBool true))] in
  let main = mk_main [] in
  Typecheck.check (prog_of [f; main])

(* --- Extra: call with wrong arg count --- *)

let tc_fail_arity () =
  let g =
    mk_method "g" TInt
      ~params:[{ p_ty = TInt; p_name = "x" }]
      [SReturn (Some (EVar "x"))]
  in
  let main = mk_main [SExpr (ECall ("g", []))] in
  Typecheck.check (prog_of [g; main])

(* --- Bytecode backend tests ---

   These exercise the AST -> bytecode compiler and the stack VM. We don't
   try to capture stdout here (would require Unix); instead we just verify
   that compile + run completes without exception on a couple of programs.
   A shell-based differential test compares interp vs VM output end-to-end. *)

let compile_runs () =
  (* int x = 1 + 2 * 3; println(x); *)
  let main = mk_main [
    SVarDecl (TInt, "x", Some (EBin (Add, EInt 1, EBin (Mul, EInt 2, EInt 3))));
    SExpr (EPrintln (EVar "x"));
  ] in
  let p = prog_of [main] in
  Typecheck.check p;
  Vm.run (Compile.compile p)

let compile_fact () =
  (* static int fact(int n) { if (n <= 1) return 1; return n * fact(n - 1); }
     main: println(fact(5)); *)
  let fact =
    mk_method "fact" TInt
      ~params:[{ p_ty = TInt; p_name = "n" }]
      [
        SIf (
          EBin (Le, EVar "n", EInt 1),
          SReturn (Some (EInt 1)),
          None
        );
        SReturn (Some (
          EBin (Mul, EVar "n",
                ECall ("fact", [EBin (Sub, EVar "n", EInt 1)]))));
      ]
  in
  let main = mk_main [SExpr (EPrintln (ECall ("fact", [EInt 5])))] in
  let p = prog_of [fact; main] in
  Typecheck.check p;
  Vm.run (Compile.compile p)

let compile_short_circuit () =
  (* int n = 0; boolean b = (n == 0) || (1 / n > 0); println(b); *)
  (* The RHS would divide by zero, so `||` must short-circuit on the LHS. *)
  let main = mk_main [
    SVarDecl (TInt, "n", Some (EInt 0));
    SVarDecl (TBool, "b",
      Some (EBin (Or,
        EBin (Eq, EVar "n", EInt 0),
        EBin (Gt, EBin (Div, EInt 1, EVar "n"), EInt 0))));
    SExpr (EPrintln (EVar "b"));
  ] in
  let p = prog_of [main] in
  Typecheck.check p;
  Vm.run (Compile.compile p)

let compile_while_concat () =
  (* int i = 0; int s = 0; while (i < 4) { s = s + i; i = i + 1; }
     println("sum=" + s); *)
  let main = mk_main [
    SVarDecl (TInt, "i", Some (EInt 0));
    SVarDecl (TInt, "s", Some (EInt 0));
    SWhile (
      EBin (Lt, EVar "i", EInt 4),
      SBlock [
        SAssign ("s", EBin (Add, EVar "s", EVar "i"));
        SAssign ("i", EBin (Add, EVar "i", EInt 1));
      ]
    );
    SExpr (EPrintln (EBin (Add, EString "sum=", EVar "s")));
  ] in
  let p = prog_of [main] in
  Typecheck.check p;
  Vm.run (Compile.compile p)

let () =
  test "tc_ok_1" tc_ok_1;
  expect_failure "tc_fail_1" tc_fail_1;
  expect_failure "tc_fail_2" tc_fail_2;
  test "run_1" run_1;
  test "run_loop" run_loop;
  expect_failure "run_div_zero" run_div_zero;
  expect_failure "tc_fail_return" tc_fail_return;
  expect_failure "tc_fail_arity" tc_fail_arity;
  test "compile_runs" compile_runs;
  test "compile_fact" compile_fact;
  test "compile_short_circuit" compile_short_circuit;
  test "compile_while_concat" compile_while_concat;
  print_endline "all tests passed"
