let () =
  let use_vm = ref false in
  let use_jvm = ref false in
  let file = ref None in
  (* Parse argv: support -vm / --vm and -jvm / --jvm anywhere; the first
     non-flag argument is the source file. Unknown flags are ignored. *)
  let argc = Array.length Sys.argv in
  for i = 1 to argc - 1 do
    let a = Sys.argv.(i) in
    if a = "-vm" || a = "--vm" then use_vm := true
    else if a = "-jvm" || a = "--jvm" then use_jvm := true
    else if !file = None
         && not (String.length a > 0 && a.[0] = '-')
    then file := Some a
  done;
  match !file with
  | None ->
      prerr_endline "usage: javac [-vm | -jvm] <file.java>"; exit 2
  | Some f ->
      let src =
        let ic = open_in f in
        let n = in_channel_length ic in
        let s = really_input_string ic n in
        close_in ic; s
      in
      try
        let toks = Javac_lib.Lexer.tokenize src in
        let prog = Javac_lib.Parser.parse toks in
        Javac_lib.Typecheck.check prog;
        if !use_jvm then begin
          let cf = Javac_lib.Jvm_compile.compile prog in
          let bytes = Javac_lib.Jvm_class.serialize cf in
          let out_path = prog.c_name ^ ".class" in
          Javac_lib.Jvm_class.write_file out_path bytes
        end
        else if !use_vm then
          Javac_lib.Vm.run (Javac_lib.Compile.compile prog)
        else
          Javac_lib.Interp.run prog
      with Failure msg ->
        prerr_endline ("error: " ^ msg); exit 1
