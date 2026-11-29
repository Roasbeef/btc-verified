# The verification ladder and what each rung trusts

Take one Bitcoin spend: a transaction input, its prevout and a script. Which program decides whether it is valid, and what does a proof about that program rely on? The project answers with a ladder. The bottom rung is a Lean rule written independently of any client. Each higher rung proves a more concrete artifact against that rule, and each trusts something the rung below does not. [Decision register](../Verification/Btcd/decisions.md) · [Current handoff](../docs/next.md) · [Wiki index](README.md)

## The ladder

The strategy was revised on November 29, 2026. The earlier target was an instruction-level proof of the unchanged btcd Linux/riscv64 ELF. That route is described below and its checked leaves remain. The ladder replaces it as the plan.

| Rung | Claim | Trusted at this rung | Status | Tracking |
| --- | --- | --- | --- | --- |
| 1. Independent Lean `ScriptCheck` | An executable spend rule, written from the BIPs and Bitcoin Core's behaviour. | The BIPs and Core's behaviour as read by us, checked against Core's vectors. | In progress. Script numbers, hashes, secp256k1 with BIP340 and the legacy and BIP143 sighashes have landed. The interpreter core, ECDSA with strict and lax DER, and BIP341 are in flight. Spend modes are not started. | [Issue #4](https://github.com/Roasbeef/btc-verified/issues/4) · [Script VM map](../Verification/Btcd/ScriptVM/README.md#building-the-independent-verdict) |
| 2. Go source of a btcd fork | The fork's `NewEngine` and `Execute` return the same verdict as `ScriptCheck`. | Go compiler and runtime, Goose, Perennial's Go semantics, the cryptographic byte-slice boundary. | Fork refactors 1 to 4 of 10 committed and pushed; 5 to 10 in progress. No engine triple yet. | [Fork route](../Verification/Btcd/ScriptVM/README.md#the-fork-route) · [Issue #5](https://github.com/Roasbeef/btc-verified/issues/5) |
| 3. A reusable RISC-V binary framework | Tooling for proofs over machine code that replaces hand-stepped traces. | The RISC-V model, or proved agreement with the official Sail model. | Designed; not started. | [Issue #7](https://github.com/Roasbeef/btc-verified/issues/7) |
| 4. btcd RISC-V binary | The linked binary computes the verdict of `ScriptCheck`. | The machine model, plus named Go runtime contracts or an allocation-free kernel. | Not started on the fork. The finality helper and a set of script leaves are checked on the unchanged v0.26.0 ELF. | [Issue #2](https://github.com/Roasbeef/btc-verified/issues/2) · [Issue #1](https://github.com/Roasbeef/btc-verified/issues/1) · [RISC-V finality](../Verification/Btcd/RiscV/README.md) |
| 5. Bitcoin Core RISC-V binary | The Core binary computes the verdict of the same rule, with no C++ source logic. | The machine model. | Not started. Until then Core is covered by the transcription proofs and the differential harness. | [Issue #6](https://github.com/Roasbeef/btc-verified/issues/6) |
| 6. Other ISAs | ARM64, then x86-64, each a separate proof against the same rule. | The machine model for each. | Not started. | [Roadmap](../reports/Bitcoin%20consensus%20verification%20roadmap.md) |

```mermaid
flowchart TD
    rule["1. Independent Lean ScriptCheck"] --> go["2. Go source of the btcd fork (Goose, Perennial)"]
    rule --> fw["3. RISC-V binary framework"]
    fw --> btcd["4. btcd RISC-V binary"]
    fw --> core["5. Bitcoin Core RISC-V binary"]
    go -. "same verdict, different artifact" .-> btcd
    btcd --> isas["6. ARM64, then x86-64"]
    core --> isas
    rule --> core
```

The parallel-work experiment is [issue #3](https://github.com/Roasbeef/btc-verified/issues/3). It changes how fast rungs advance, not what they claim.

## Why the first route reached the Go runtime

The first plan proved the unchanged btcd binary at the instruction level. At that level there is no boundary between btcd code and the Go runtime; both are instructions in one image. Two paths showed it.

The tokenizer stores a pointer. The compiler therefore emits a write barrier, and the barrier can flush the garbage-collector buffer and switch to the system stack. The one-byte token proofs had to follow that flush.

The set of OP_SUCCESS opcodes is a Go map. Building it at initialization runs hashing, `runtime.mapassign` and `runtime.memmove`. The scanner proof therefore had to follow map insertion.

The finality helper did not show this because it is a leaf that does not allocate. Its proof stayed inside btcd's own code. A full engine allocates, so the same discipline would have meant proving the runtime. [Script VM runtime surface](../Verification/Btcd/ScriptVM/README.md#reducing-the-linked-runtime-surface) · [Lab notebook](../Verification/Btcd/log.md)

## What each rung trusts

A proof over Go source and a proof over a binary differ in what they assume and what they cover.

| | Go source (rung 2) | Binary (rungs 4 to 6) |
| --- | --- | --- |
| Trusted components | Go compiler, Go runtime, Goose, Perennial's Go semantics, the cryptographic boundary. | The machine model of the instruction set, the ELF loading and ABI assumptions, the cryptographic boundary until discharged, and any named runtime contracts. |
| Catches compiler or runtime bugs | No. | Yes, for the instructions actually executed. |
| Survives a Go version bump | Yes, if Goose still translates the source. | No. A new build needs a new artifact check; unchanged symbols can be reused after comparing their bytes. |
| Covers other architectures | Yes, one proof for all. | No. Each instruction set needs its own proof. |
| Termination | Partial correctness; termination is a separate argument. | Finite return is part of the theorem. |
| What the claim is about | A fork of btcd, until its changes are upstreamed or proved equivalent. | One authenticated executable. |

The source-level claim is weaker about what runs and stronger about reuse. Closing the gap to the btcd release means upstreaming the fork's changes or proving the fork equivalent. The binary rungs stay in the plan because the instruction level remains the end claim. [Decisions D8 to D13](../Verification/Btcd/decisions.md#d8--move-the-primary-btcd-claim-to-go-source-level)

## How Goose and Perennial connect Go to the rule

Goose translates Go source to a GooseLang term. For the finality helper that term is checked in as `Verification/Btcd/BtcdGoose.lean` and regenerated by `check.sh`, which compares the output to the snapshot. Perennial supplies the semantics of GooseLang and a separation logic over it.

`Verification/Btcd/Proof.lean` proves a triple about the translated function. Its result is a plain Lean function, defined in `BtcVerified/Impl/Btcd/Finality.lean`. `BtcVerified/Impl/Btcd/Refinement.lean` then proves that this function equals the consensus predicate. Chaining the two gives the Go function's result in terms of the Bitcoin rule.

Perennial's ordinary weakest precondition gives partial correctness: the postcondition holds if the call returns. Termination is argued separately, as the finality proof does for its input loop with a decreasing measure. The same shape is the plan for the engine, with `ScriptCheck` in place of the finality predicate. A spike on November 29, 2026 found that Goose translates all of `txscript/v2` v2.0.0 with no errors but rejects the two secp256k1 packages, which motivates the fork refactors. [Source proof](../Verification/Btcd/README.md) · [Spike result](../Verification/Btcd/log.md#2026-11-29--goose-spike-and-the-strategy-change) · [Generated helper](../Verification/Btcd/BtcdGoose.lean) · [Shared contract](../BtcVerified/Impl/Btcd/Finality.lean) · [Equality to the rule](../BtcVerified/Impl/Btcd/Refinement.lean)

## Bitcoin Core and C++

There is no Lean program logic for C++, and the plan does not build one. Today Core is covered in two ways. The transcription proofs under `BtcVerified/Impl/BitcoinCore/` restate Core algorithms in Lean and prove them against the specification. The differential harness compares Core and the Lean rule on finite inputs; those are test results, not proofs.

The later rung proves a Core RISC-V binary directly against the same Lean rule. It needs the binary framework and no C++ semantics. One possible intermediate rung is LLVM IR as a shared layer for Clang and TinyGo output. That is an open evaluation. [Issue #6](https://github.com/Roasbeef/btc-verified/issues/6) · [Core transcriptions](../BtcVerified/Impl/README.md)

## The binary framework

The existing binary proofs cost about 16 Lean lines per instruction, about 650 steps in about 11.7K lines, and they are tied to the offsets of one build. A framework should lower that cost and remove the tie. It has seven components.

1. The official Sail RISC-V model, or proved agreement with it, with faulting memory, so that an invalid access is a modeled outcome and not an assumption.
2. A symbolic-execution tactic that steps straight-line code without a hand-written step lemma per instruction.
3. Separation-style memory reasoning with a frame rule, so a proof about one region carries over when other memory changes.
4. Per-symbol function contracts, so a caller proof uses a callee's contract and not its instructions.
5. A loop rule with an invariant and a measure, which also gives finite return.
6. Layout-independent statements, so a rebuild moves addresses without invalidating the claim.
7. A named list of Go runtime contracts, to be proved or trusted explicitly.

The aim is fewer lines per instruction, general contracts instead of single paths, and rebuilds that recheck instead of rewrite. The work is tracked in [issue #7](https://github.com/Roasbeef/btc-verified/issues/7). [RISC-V architecture guide](../Verification/Btcd/RiscV/architecture.md) · [ISA models](isa-models.md)
