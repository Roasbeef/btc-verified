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

## What would be trusted

The translator, the Gleam compiler, and the runtime: on the Erlang target, a large virtual machine with its own garbage collector and scheduler. A stronger variant would translate the compiler's Core Erlang output instead of Gleam source, which removes the Gleam compiler from the trusted set. That is the same idea as the LLVM IR evaluation for Go and C++, and there is academic work on formal semantics for Core Erlang to build on. [LLVM IR evaluation, issue #6](https://github.com/Roasbeef/btc-verified/issues/6)

## Verdict

For pure Gleam, such as a workflow's step logic, a parser or a state-transition function, a source translator plus ordinary Lean proofs looks like a small project. For supervised, message-passing code it is a research project. A sensible first experiment would take one pure Loom function, translate it by hand to see what a translator must handle, and prove it against a specification written first. [Verification ladder](verification-ladder.md) · [Wiki index](README.md)
