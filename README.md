# javac-ocaml

A Java-subset compiler written in **OCaml**, from scratch, with three independent execution backends:

1. **Tree-walking interpreter** — evaluates the AST directly.
2. **Stack-VM bytecode** — compiles the AST to a custom stack-based IR and runs it on a built-in VM.
3. **JVM `.class` emitter** — emits standard Java 8 class files (major version 52, with a valid `StackMapTable`) that run on any JVM via `java -cp . ClassName`.

All three backends produce byte-identical output to the reference `javac`/`java` toolchain on every example program.

---

## Quick start

```bash
# OCaml + dune required (tested on OCaml 5.1.0 / dune 3.22).
# Build:
dune build

# Run an example via the tree-walking interpreter (default):
dune exec bin/main.exe -- examples/Fact.java
# => 3628800

# Run it through the stack-VM backend:
dune exec bin/main.exe -- -vm examples/Fact.java

# Emit a real JVM .class file and run it with the standard `java`:
dune exec bin/main.exe -- -jvm examples/Fact.java
java -cp . Fact
# => 3628800
```

---

## Supported Java subset

- A single top-level `class` containing `static` methods.
- Primitive types: `int`, `boolean`, `String`.
- `void` return type.
- Local variable declarations with lexical scopes; no redeclaration in the same scope.
- Arithmetic: `+ - * / %` (with `+` overloaded for string concatenation, including `int + String` / `String + int` in either order).
- Comparisons: `== != < > <= >=` (generic equality for `int`, `boolean`, `String`).
- Logical operators: `&& || !` (with short-circuit evaluation).
- Unary `-`, `!`.
- Control flow: `if` / `else`, `while`, `for` (desugared to `while`).
- `return` with or without a value.
- Static method calls across methods of the same class; forward references are allowed.
- `System.out.println(...)` for `int`, `boolean`, and `String`.
- `public static void main(String[] args)` entry point.

Not supported: arrays, objects, `new`, multiple classes, inheritance, casts, fields, `this`, exceptions.

---

## Project layout

```
javac-ocaml/
├── bin/main.ml           Driver. Parses CLI flags; runs the chosen backend.
├── lib/
│   ├── token.ml          Tokens produced by the lexer.
│   ├── ast.ml            AST types.
│   ├── lexer.ml          Hand-written lexer (whitespace, comments, strings,
│   │                      keywords, 2-char operators, source positions).
│   ├── parser.ml         Recursive-descent parser with precedence climbing.
│   ├── typecheck.ml      Scoped type checker; catches type mismatches,
│   │                      unknown vars/methods, arity errors, missing returns.
│   ├── interp.ml         Tree-walking interpreter.
│   ├── bytecode.ml       Stack-VM instruction set + pretty printer.
│   ├── compile.ml        AST → stack-VM bytecode (slot allocation,
│   │                      short-circuit lowering, jump fixups).
│   ├── vm.ml             Stack-VM executor with frames, locals, and CALL/RET.
│   ├── jvm_class.ml      Constant-pool builder + class-file byte serializer
│   │                      (per JVM Spec §4), including StackMapTable.
│   └── jvm_compile.ml    AST → JVM bytecode (StringBuilder-based concat,
│                          materialize-bool pattern for comparisons,
│                          full-frame StackMapTable emission).
├── test/test_compiler.ml In-process tests covering interp + bytecode + VM.
└── examples/             Hello, Fact, FizzBuzz, Fib, Gcd, Prime — all run
                          on every backend and match `javac`/`java` exactly.
```

---

## Pipeline

```
              Java source
                   │
                   ▼
              Lexer (lexer.ml)  →  Token.located list
                   │
                   ▼
              Parser (parser.ml) →  Ast.program
                   │
                   ▼
              Typechecker (typecheck.ml)
                   │
           ┌───────┼───────────────────────┐
           ▼       ▼                       ▼
       interp   compile.ml →            jvm_compile.ml →
                bytecode.ml              jvm_class.ml
                  │                           │
                  ▼                           ▼
                vm.ml                  .class file → `java`
```

- **interp**: direct AST walk; short-circuit via OCaml's `&&`/`||`; `return` implemented as an internal exception.
- **bytecode VM**: custom stack IR with 20 opcodes (`PUSH_INT/BOOL/STR`, `LOAD/STORE`, `ADD_I/…/MOD_I`, `CONCAT`, `EQ/NEQ`, `LT_I/…`, `NOT`, `JMP/JMP_IF_FALSE/JMP_IF_TRUE`, `CALL/RET/RET_VOID`, `PRINTLN_I/B/S`, `POP`, `NEG_I`). Frames have locals arrays and an operand stack; `CALL` pushes a frame, `RET` pops.
- **JVM backend**: hand-written class file writer. Builds a de-duplicated constant pool. Emits bytecode that leaves operands on the JVM operand stack and uses `java.lang.StringBuilder` for string concatenation. Tracks a symbolic frame during emission to compute `max_stack`, `max_locals`, and a `StackMapTable` with `full_frame` entries at every branch target. Targets major version 52 (Java 8) and passes `java -Xverify:all` cleanly on every example.

---

## Testing

```bash
dune runtest
```

The in-process suite covers:

- Positive cases: factorial, arithmetic precedence, while loops with accumulator, string concatenation with int coercion, short-circuit evaluation.
- Negative cases: bad initializer types, comparisons of mismatched types, wrong return type, wrong arity, missing return, duplicate declaration, unknown variable / method, non-bool `if` condition.
- Compile-then-run: smoke tests that the bytecode path executes factorial and short-circuit programs end-to-end.

A sibling repository contains the same compiler implemented in Haskell, plus a cross-implementation differential test that verifies every example produces byte-identical output across **seven** paths: real `javac`/`java`, OCaml interpreter, OCaml VM, OCaml JVM, Haskell interpreter, Haskell VM, and Haskell JVM.

---

## Dependencies

- OCaml ≥ 5.1 (only the standard library is used).
- dune ≥ 3.0.

No external libraries — no `ocamllex`, no `menhir`, no `containers`, no `Angstrom`. The lexer and parser are hand-written; the JVM class file writer is hand-written against the JVM specification.

---

## License

MIT.
