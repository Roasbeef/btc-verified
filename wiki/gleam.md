# Would the Goose approach work for Gleam?

Loom, the coordinator proposed for parallel proof work, is written in Gleam. Suppose we wanted to prove that one of its workflow steps computes what a Lean specification says, the way `asBool` is proved against `castToBool`. Would a translator like Goose and a logic like Perennial be the right tools? For most Gleam code a much lighter method would do. This page is an assessment from the design of the language; nothing here has been built or tested. [What is borrowed and what is new](prior-work.md) · [Reading a triple](triples.md) · [Loom pilot, issue #3](https://github.com/Roasbeef/btc-verified/issues/3)

## Why Go needed so much machinery

Go code mutates memory through pointers, so a proof must track which memory each function may touch. That is what the `before` and `after` parts of a triple carry, and it is why Goose emits a program as data with a separate semantics instead of ordinary Lean functions. Most of the effort in the stack proofs goes into slices that share memory and are updated in place. [Stack predicate](../Verification/Btcd/TxscriptStack.lean)

## What Gleam removes

Gleam values are immutable. There is no heap for a proof to track and no aliasing to rule out, so ownership has nothing to do in ordinary code.

The language already has the shape of Lean. Custom types, pattern matching, pure functions and `Result` for errors map almost one to one onto Lean definitions. A translator could emit ordinary Lean functions directly.

The proofs would then be plain Lean. "This Gleam function equals this specification" becomes a theorem about two functions, proved by induction and case analysis, with no triples and no program logic. Gleam also has no null and no undefined behaviour to model.

## Where the work would be

| Feature | What it needs |
| --- | --- |
| Recursion | Gleam accepts any recursive function. Lean needs an argument that each one terminates, or a fallback that weakens what is claimed. |
| Integers | Arbitrary precision on the Erlang virtual machine, 64-bit floating point on JavaScript. A proof would be about one target. |
| `let assert`, `panic`, `todo` | These abort. The translation must model them, for instance as a failure result, and the specification must say when they cannot occur. |
| `@external` functions | Erlang or JavaScript code behind a Gleam signature. Each would be a trusted contract, the role the cryptographic boundary plays for btcd. |
| Bit arrays, floats, dynamic values | Each needs a model that matches the chosen target. |
| Processes, mailboxes, supervision | Concurrent actors need a real program logic, closer to Perennial's concurrency rules than to anything the Script proofs use. This is the hard part. |

## What would be trusted, and which layer to translate

Gleam does not run directly. Since version 1.19 (October 2026) the Gleam compiler no longer writes Erlang source. Its announcement says: "Previously Gleam generated Erlang source code, now it generates Erlang abstract forms", the syntax tree the Erlang compiler builds after parsing, which lets Gleam skip that compiler's tokeniser and parser. The Erlang compiler still does the rest, lowering in stages: to Core Erlang, a small functional intermediate language; then to instructions for the BEAM register machine; and, on virtual machines that use the just-in-time compiler, to native code. The same announcement considers emitting BEAM bytecode directly and judges it unlikely to be worth doing. A translator can read any of those layers. Each step down removes a compiler stage from what is trusted and makes the proofs harder. [Gleam 1.19 announcement](https://gleam.run/news/gleam-doesnt-compile-to-erlang-source-anymore) · [Changelog](https://github.com/gleam-lang/gleam/blob/main/changelog/v1.19.md)

| Layer translated | Removed from the trusted set | Cost of proofs |
| --- | --- | --- |
| Gleam source | Nothing | Lowest. Types and structure are intact, so proofs are plain Lean about functions. |
| Erlang abstract forms | The Gleam compiler | Low to moderate. This is exactly what Gleam hands to the Erlang compiler, a documented tree with functions, clauses and patterns still visible. It is untyped, so a proof must carry the type facts Gleam had. |
| Core Erlang | The Gleam compiler and the front end of the Erlang compiler | Moderate. The language is small, about a dozen constructs, but untyped, so a proof must carry the type facts Gleam had. |
| BEAM instructions | The rest of the Erlang compiler | High. Well over a hundred instructions, no official formal specification, and a format that changes between releases. |

The BEAM instructions are a poor target for four reasons. Structure is gone: a pattern match becomes jumps over registers, which brings back the instruction-by-instruction stepping the RISC-V proofs in this repository are trying to leave behind. The hard parts are not in the instructions: processes, mailboxes, garbage collection and scheduling live in the runtime, so they stay trusted whichever layer is translated. The instructions are not the last layer either, since the just-in-time compiler turns them into native code. And the payoff is weaker than for RISC-V, which has an official machine-readable model and is the instruction set proof-of-execution systems run; BEAM has neither. [Why RISC-V is the end claim here](verification-ladder.md) · [Binary framework, issue #7](https://github.com/Roasbeef/btc-verified/issues/7)

There are two reasonable middle layers. The abstract forms are the natural seam since 1.19: they are the boundary between the two compilers, so translating them takes the whole Gleam compiler out of the trusted set while keeping the program's shape. Core Erlang is one stage further down. It is close to a lambda calculus, the compiler can print it for any module, and there is academic work giving it a machine-checked semantics to start from, which the abstract forms lack as far as we know. Either plays the part LLVM IR plays in the evaluation for Go and C++: a layer below source that takes the language's own compiler out of the trusted set. [LLVM IR evaluation, issue #6](https://github.com/Roasbeef/btc-verified/issues/6)

The order that follows is the one this project uses for btcd. Translate source first; that is where the specifications and invariants get written, and it is cheap. Add the abstract forms or Core Erlang only if the Gleam compiler must leave the trusted set. For pure code the check "this lower-level function equals that Lean function" could be largely automated per function, so nothing proved at source level would be redone by hand. Go to the instructions only if someone needs that claim.

The 1.19 change is quoted from Gleam's announcement and changelog. The rest of the comparison is from general knowledge of the Erlang toolchain. None of it was tested for this page.

## Verdict

For pure Gleam, such as a workflow's step logic, a parser or a state-transition function, a source translator plus ordinary Lean proofs looks like a small project. For supervised, message-passing code it is a research project. A sensible first experiment would take one pure Loom function, translate it by hand to see what a translator must handle, and prove it against a specification written first. [Verification ladder](verification-ladder.md) · [Wiki index](README.md)
