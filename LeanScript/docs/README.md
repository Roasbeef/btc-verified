# The LeanScript book

This book explains LeanScript from a first example to the full set of
theorems. Each chapter starts from a small example taken from the library or
from `Tests/`, explains how and why it works, and then states the theorems.
Chapters build on each other, so read them in order the first time.

| Chapter | You will learn |
|---|---|
| [1. Getting started](01-getting-started.md) | How to import LeanScript from another Lake project, write a first `policy`, compile it and read its proved bounds |
| [2. Conditions](02-conditions.md) | Layer (a): the `policy` block and requirement lists; the core language `Cond`, `Policy`, the two meanings of a condition, the satisfier, signing, the main iff theorem |
| [3. Taproot outputs](03-taproot.md) | Layer (b): the `taproot` block; leaves, trees, control blocks, the output-level iff theorem, assembling a signed transaction |
| [4. State machines](04-machines.md) | Layer (c): `Machine`, `Compiled`, refinement, completeness, lineage, the CCV counter end to end |
| [5. Proving](05-proving.md) | How to state and prove properties; run lemmas and macros; collisions as disjuncts; differential tests |
| [6. layertree](06-layertree.md) | The case study: layertree's dense tree coin with `EXIT_1` and `JOIN_0` |
| [7. Architecture](07-architecture.md) | Module graph, compile pipeline, proof flow, with diagrams |
| [8. Trust and limits](08-trust-and-limits.md) | Trust base, assumptions, what is not done |

Reading paths:

- Know which guarantee you get: `policy` and `taproot` blocks are compiled
  by a compiler proved once, with nothing to prove per contract; a
  `machine` block is a model whose script you supply and prove against it
  (chapter 4, "Policies and machines are proved differently").

- To use layer (a) or (b) only: chapters 1 to 3, then the trust table in
  chapter 8.
- To prove properties of a protocol: chapters 1 to 5.
- To read the layertree work: chapters 4 to 6.
- To change the library: chapters 5 and 7.

## If you know Bitcoin Script but not Lean

LeanScript statements are Lean theorems. Four conventions cover most of what
you will meet.

| You see | It means |
|---|---|
| `def f (x : T) : U := e` | a definition: `f` takes an `x` of type `T` and returns a `U` |
| `theorem t (h₁ : P) (h₂ : Q) : R` | if `P` and `Q` hold, then `R` holds. Hypotheses come before the colon, the conclusion after it |
| `A ↔ B`, `A ∧ B`, `A ∨ B`, `∃ x, P x` | A if and only if B; A and B; A or B; some `x` makes `P x` true |
| `Option T`, `some v`, `none` | a result that may be absent. `.ok ()` and `.error e` are the success and failure of the interpreter |
| `#guard e` | a check the compiler runs when it reads the file. A failing `#guard` is a build error |
| `#eval e` | print the value of `e` |
| `decide +kernel` | prove a closed statement by computing it inside Lean's trusted kernel |
| `List UInt8` | a byte string |

A name such as `Cond.run_sound` is the theorem `run_sound` in the namespace
`Cond`. A dotted call such as `(vault k₁ k₂ 144).compile` calls the function
`compile` of the value's type. Hypothesis names in theorem statements follow
a habit: `hwf` is "well-formed", `hc` is "compiles", `hpre` is "precondition".

## If you know Lean but not Bitcoin Script

| Term | Meaning |
|---|---|
| script | a program of opcodes (byte values). It runs on a stack of byte strings |
| witness | the byte strings a spender supplies. They become the initial stack |
| spend rule | the function deciding whether a witness satisfies a script. `BtcLean` defines it as `verifyScript` |
| Taproot output | a 32-byte key `q` that commits to an internal key and a Merkle tree of scripts |
| leaf | one script in that tree |
| control block | the bytes proving that a leaf script belongs to `q` |
| key path | spending with one signature under `q`, revealing no script |
| script path | spending by revealing a leaf, a control block and the leaf's witness items |
| tapscript | the dialect of script that leaves run in (BIP342) |
| signature hash (sighash) | the 32-byte message a signature signs; it commits to the transaction and the spent outputs |

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| BIP | Bitcoin Improvement Proposal. BIP340 is Schnorr signatures, BIP341 Taproot, BIP342 tapscript, BIP65 `OP_CHECKLOCKTIMEVERIFY`, BIP68 relative lock times, BIP112 `OP_CHECKSEQUENCEVERIFY`, BIP347 `OP_CAT`, BIP348 `OP_CHECKSIGFROMSTACK`, BIP443 `OP_CHECKCONTRACTVERIFY` |
| CLTV, CSV | `OP_CHECKLOCKTIMEVERIFY`, `OP_CHECKSEQUENCEVERIFY` |
| CCV | `OP_CHECKCONTRACTVERIFY` |
| CSFS | `OP_CHECKSIGFROMSTACK` |
| NUMS | nothing-up-my-sleeve: a public key with no known secret key |
| P2TR, P2WSH | pay-to-Taproot, pay-to-witness-script-hash |
| HTLC | hash-time-locked contract |

Next: [1. Getting started](01-getting-started.md).
