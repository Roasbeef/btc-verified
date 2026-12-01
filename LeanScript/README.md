# LeanScript

LeanScript is a Lean 4 library for writing Bitcoin spending conditions and
protocols as Lean terms, proving properties of them, and compiling them to
script bytes and signed transactions.

It is its own Lake library (`lean_lib LeanScript`, root `LeanScript.lean`,
namespace `LeanScript`). Other Lake projects can import it. It is not tied
to Miniscript: the primitives are a parameter, and the standard ones
(signatures, hash locks, time locks, thresholds) are one instance.

## Why

A script is a program that decides whether a spend is valid. Most scripts
are written as bytes and tested. LeanScript starts one level up. You state
what a spend must prove, you prove properties of that statement in Lean, and
the compiler produces bytes that are proved to mean the statement. The proof
is against `BtcLean`, this repository's executable model of Bitcoin's spend
rule, so "the script accepts" has one definition throughout.

## How

1. A condition or protocol is a Lean value (`Cond`, `TapOutput`, `Machine`).
   `policy` and `taproot` blocks write the first two as named branches.
2. Each value has a meaning stated without reference to the stack.
3. A compiler turns the value into script bytes, a Taproot tree and control
   blocks.
4. A theorem says the real rule accepts a witness exactly when the meaning
   holds, or when a named hash collision occurs.
5. A satisfier and a signing interface produce witnesses and whole signed
   transactions, with a theorem that they pass the rule.

## A first example

A vault where `cold` may spend at any time and `hot` may spend after a
relative delay. From `LeanScript/Examples/Vault.lean`:

```lean
policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot
```

Each line after `where` is a named branch: a list of requirements, all of
which a spend through that branch must meet. The spender picks the branch.
The block defines `vault` as a term of the core language, the same term
you would write by hand (`vault_eq_core` proves it by `rfl`):

```lean
.orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot))
```

`#explain vault` prints the branches as sentences:

```
cold: cold signs
hot: the input's relative lock time is at least delay; hot signs
```

`(vault cold hot delay).compile` gives the tapscript bytes. The theorem
`vault_spend` says that every spend the Taproot rule accepts through this
leaf is signed by `cold`, or is signed by `hot` in a transaction of version
at least 2 whose input sequence, as a BIP68 block count, is at least
`delay`. [Chapter 1](docs/01-getting-started.md) builds this example step by
step.

## The three layers

**(a) Conditions.** A `policy` block writes a condition as named branches
of requirements and elaborates to the core language: `Cond`, a small
language of conditions over a family of primitives, indexed by what the
compiled fragment leaves on the stack. `Policy` instantiates it with the standard primitives. A condition compiles
to tapscript with an iff theorem against Core's `ExecuteWitnessScript`
(`Cond.executeWitnessScript_iff`). A satisfier builds witnesses from
signatures and preimages, and a signing interface calls an oracle for BIP342
signatures. [Chapter 2](docs/02-conditions.md).

**(b) Taproot outputs.** A `taproot` block writes an output as a key line
and named branches, one leaf per branch. It elaborates to a `TapOutput`: an
internal key and a tree of `LeafSpec` leaves. The library computes the
output key and the control block of every leaf, proves that the spend rule accepts exactly a key-path spend or
a script-path spend of a leaf (`TapOutput.verifyScript_iff`), and assembles
signed transactions (`assemble`) whose inputs provably pass the script check.
The completeness direction rests on the hypothesis `CommitmentBinding`, or
else exposes a named collision. [Chapter 3](docs/03-taproot.md).

**(c) State machines.** A `Machine` is states, labelled transitions, guards,
next states and required outputs. A `Compiled` realises it as a tree of
program leaves over the extended interpreter in `BtcLean/Script/Ext`
(`OP_CAT`, `OP_CHECKSIGFROMSTACK` (CSFS), `OP_CHECKCONTRACTVERIFY` (CCV), part of
`OP_TX`). Generic theorems give refinement (an accepted spend is a guarded
transition), completeness and lineage (invariants hold along chains of
spends). A counter and a model of layertree's dense tree coin are proved end
to end. These opcodes are proposals, not consensus. [Chapter
4](docs/04-machines.md) and [chapter 6](docs/06-layertree.md).

## Status

| Layer | What is proved | Status |
|---|---|---|
| (a) Conditions | Compilation to tapscript iff the condition evaluates; satisfier and signing; bounds | Complete for tapscript. Witness v0 bytes are generated, with no proofs |
| (b) Taproot outputs | Output-level iff; control blocks; satisfier; assembler | Complete under `CommitmentBinding`, or a named collision |
| (c) State machines | Refinement, completeness, lineage; counter; layertree `EXIT_1` at any depth, `JOIN_0`, combined machine | Proved for those machines. `JOINK_2` and `UPDATE` are generated, not proved. Opcodes are proposals |

## Contents

The documentation is a short book. Read it in order, or start from the index
in [`docs/README.md`](docs/README.md).

| Chapter | Topic |
|---|---|
| [1. Getting started](docs/01-getting-started.md) | Import the library, compile and prove a first condition |
| [2. Conditions](docs/02-conditions.md) | Layer (a): `Cond`, `Policy`, satisfier, signing, the iff theorem |
| [3. Taproot outputs](docs/03-taproot.md) | Layer (b): leaves, trees, control blocks, assembling a signed spend |
| [4. State machines](docs/04-machines.md) | Layer (c): `Machine`, `Compiled`, refinement, lineage, the counter |
| [5. Proving](docs/05-proving.md) | Run lemmas, macros, collisions as disjuncts, differential tests |
| [6. layertree](docs/06-layertree.md) | The tree coin case study |
| [7. Architecture](docs/07-architecture.md) | Module graph and pipelines |
| [8. Trust and limits](docs/08-trust-and-limits.md) | Assumptions, what is not done |
