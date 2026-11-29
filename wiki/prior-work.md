# What is borrowed and what is new

A proof that btcd's `asBool` returns the Lean rule's `castToBool` uses a logic from 2015, a translator built for file systems, and a method an operating-system kernel proved out in 2009. Which parts of this project are established practice, and which had not been done before? [Reading a triple](triples.md) · [Verification ladder](verification-ladder.md) · [Wiki index](README.md)

## Where the tools come from

**Iris** is a framework for separation logic: assertions that describe which memory a piece of code owns, and rules for combining proofs about disjoint memory. Its site describes it as "a framework that can be used for reasoning about safety of concurrent programs". The first paper appeared at POPL 2015. It was built in Rocq, and a Lean port now exists. [Iris](https://iris-project.org/) · [iris-lean](https://github.com/leanprover-community/iris-lean)

**Perennial** is built on Iris. Its repository describes it as "Perennial's goose framework and program proofs, in Lean 4 on top of iris-lean", for "verifying concurrent storage and distributed systems". The original work was in Rocq and appeared at SOSP 2019. It was designed for programs that must survive crashes and run concurrently, which is the hard part of a file system. [Perennial](https://github.com/mit-pdos/perennial)

**Goose** is the translator. It reads Go source and emits a program in GooseLang, a small language whose rules Perennial defines. The original Goose described itself as converting "a subset of Go" and said plainly that "the translator and semantics are trusted; you can view the process as giving a semantics to Go". Its development has since moved into the Perennial repository, where the translator emits Lean. Perennial's README lists the trusted base as "semantics, goose, trusted models, trust lists, and `assume`s". [Archived Goose](https://github.com/goose-lang/goose) · [What this project trusts](verification-ladder.md#what-each-rung-trusts)

Systems verified with Perennial include GoJournal, a concurrent crash-safe journaling system (OSDI 2021), and vMVCC, a transaction library (OSDI 2023). A verified NFS server and a framework for distributed systems were also built on it; those two are recalled from the literature and were not checked against a source when this page was written. [Papers listed by the Iris project](https://iris-project.org/)

The Script engine is an easy client by comparison. It is single-threaded and keeps no state across a crash, so the proofs here use ordinary triples and none of Perennial's crash or concurrency rules.

## What is established practice

| Idea | Where it was established |
| --- | --- |
| Triples: a precondition, code and a postcondition | Hoare logic, 1969 |
| Ownership of memory, so a proof about one function ignores the rest of the heap | Separation logic, around 2001; Iris, 2015 |
| Proving an implementation against a separate specification | The seL4 kernel, the CompCert compiler, the IronFleet and Verdi distributed systems |
| Translating source code into a prover and trusting the translation | Goose, for Perennial |
| An executable specification checked against a reference implementation's test vectors | Common for the Ethereum virtual machine; the same role the vector replays play here |
| Machine-checked cryptographic primitives | HACL*, Fiat Cryptography, s2n-bignum, and Verified Garbage, which this project compares itself with |
| Formal models of Bitcoin Script as a language | Several academic formalisations; Simplicity was designed with machine-checked semantics |

The right-hand column is from general knowledge of the field. No literature search was done for this page, so treat it as orientation and not as a survey. [Verified Garbage comparison](isa-models.md)

## What appears to be new

To our knowledge, and with the same caveat that no literature search was done:

**The target.** Earlier formalisations of Script model the language. They do not prove that a node people run implements it. Here the claim is about btcd's engine, translated from its Go source, against a rule written independently of it. [Go proofs](../Verification/Btcd/README.md)

**The independent rule and how it was checked.** The Lean `scriptCheck` was written from the BIPs and from Bitcoin Core's behaviour, not derived from btcd, and it agrees with every Bitcoin Core vector it was run against, including the Taproot script-path set. [Rule and vector results](../BtcVerified/Script/README.md)

**Conformance checks as a by-product of stating contracts.** Stating that a Go function equals a Lean function written from the specification is itself a test of the implementation against that specification, and it needs neither fuzzing nor a second client. Where the statement could not be made as intended, the proof gained a stated precondition or the fork was aligned with the specification. [Register of preconditions and alignments](../Verification/Btcd/findings.md)

**One kernel for both sides.** The Bitcoin rule uses mathlib and the Go proofs use Perennial and Iris. Both are checked in one Lean workspace, so the theorem that connects them is a single checked statement and not two proofs joined by a shared source file. [Decision D15](../Verification/Btcd/decisions.md)

**Who wrote the proofs.** The rule, the fork refactors and the triples so far were written by coding agents working in parallel against frozen interfaces, with a person choosing the direction and deciding each open question. The Perennial systems above were multi-year efforts by research groups. That difference says as much about the tools maturing as about the method. [Parallel-work experiment](https://github.com/Roasbeef/btc-verified/issues/3)

## Why the same method is not applied to Bitcoin Core

The method does exist for C++. BRiCk describes itself as "a program logic for verifying concurrent C++ in Rocq", with a code generator, `cpp2v`, that turns a C++ source file into a syntax tree for the prover. Using it here would add a second prover and a bridge between its statement of the rule and the Lean one. [BRiCk](https://github.com/SkyLabsAI/BRiCk)

Writing the equivalent in Lean is a much larger job than Goose was, because Go avoids what makes C++ hard to model. Every Go program has a defined meaning; C++ has undefined behaviour, so the semantics must say exactly when a program has none. Go's garbage collector means a proof never reasons about freeing memory; C++ needs lifetimes and destructors. And the language is far larger: exceptions, templates, inheritance, references and move semantics each need rules, where Goose handles only a subset of Go.

That is why the ladder takes Bitcoin Core from the Lean rule straight to its compiled binary. At the instruction level the C++ has already been compiled away, and one machine model serves both clients. [Bitcoin Core and C++](verification-ladder.md#bitcoin-core-and-c) · [LLVM IR as a middle layer, issue #6](https://github.com/Roasbeef/btc-verified/issues/6)
