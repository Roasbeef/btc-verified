# The verification ladder and what each rung trusts

Take one Bitcoin spend: a transaction input, its prevout and a script. Which program decides whether it is valid, and what does a proof about that program rely on? The project answers with a ladder. The bottom rung is a Lean rule written independently of any client. Each higher rung proves a more concrete artifact against that rule, and each trusts something the rung below does not. [Decision register](../Verification/Btcd/decisions.md) · [Current handoff](../docs/next.md) · [Wiki index](README.md)

## The ladder

The strategy was revised on November 29, 2026. The earlier target was an instruction-level proof of the unchanged btcd Linux/riscv64 ELF. That route is described below and its checked leaves remain. The ladder replaces it as the plan.

| Rung | Claim | Trusted at this rung | Status | Tracking |
| --- | --- | --- | --- | --- |
| 1. Independent Lean `ScriptCheck` | An executable spend rule, written from the BIPs and Bitcoin Core's behaviour. | The BIPs and Core's behaviour as read by us, checked against Core's vectors. | Complete as a specification, under all 21 of Core's script verification flags (the 7 consensus and 14 policy flags). The complete rule agrees with Bitcoin Core v28.0 data: 1,207 of 1,207 `script_tests.json` rows on verdict and error name (the 457 policy-flag rows included), 120 of 120 `tx_valid.json` rows, 84 of 84 script-decided `tx_invalid.json` rows (the 14 policy-flag rows included; the 9 `BADTX` rows fail `CheckTransaction`, outside the script rule), all 190 flag sets of Core's maximal- and minimal-flags checks, and 4,252 of 4,252 checks over all 2,244 `script_assets_test.json` entries, which by the proved flag monotonicity decide Core's rule over all 64 consensus flag combinations. With the policy flags off the rule is the consensus rule (`verifyScriptWith_none`), and every flag only adds failures given Core's flag assertions (`verifyScriptWith_mono`). The spend-modes merge is in, and the full build, the axiom audit, the module audit and `lake test` pass on Lean 4.34.1. The opcode table is compared on all 256 bytes with a table parsed from Core's source, every Core v28.0 JSON vector file that concerns scripts or signatures runs from the tree, three fresh dumps of Core's Taproot test generator (5,435 checks each) and seventeen recorded mainnet spends agree with the rule, and `p` and `n` are proved prime with the secp256k1 group law proved in `BtcLean`. Evidence gaps are tracked in issue #20. | [Issue #4](https://github.com/Roasbeef/btclean/issues/4) · [Issue #20](https://github.com/Roasbeef/btclean/issues/20) · [Script VM map](../Verification/Btcd/ScriptVM/README.md#building-the-independent-verdict) |
| 2. Go source of a btcd fork | The fork's `NewEngine` and `Execute` return the same verdict as `ScriptCheck`. | Go compiler and runtime, Goose, Perennial's Go semantics, the cryptographic byte-slice boundary. | The Go-source statement is proved under stated assumptions (snapshot of fork commit `528b8f3f`). `newEngine_execute_any`: for a spend meeting those assumptions, the fork's `NewEngine` either returns an error and the Lean `verifyScript` fails the spend, or returns an engine on which `Execute` returns `nil` exactly when `verifyScript` accepts, for every kind of spend; `newEngine_execute_any_scriptCheck` is the same against `scriptCheck`. One kernel also checks the finality rule with its Go proof. The assumptions are the cryptographic contracts, some standard-library and package-state facts, caller facts, flag conditions, size bounds and a condition on a recorded witness program that reads as false (a 32-byte version 1 program under the TAPROOT flag reads as true; for a version 0 program, the hashes of the witness's last element read as true); the statement is partial correctness. All seven `scriptcrypto` leaves are proved from the secp256k1 sources; primality of `p`, closure of `add` and the cofactor fact of issue #21 (`n⋅P = O` for every point on the curve) are proved in `BtcLean`, so the Go proofs assume no fact about the curve. Not built in the documentation change. |  [Fork route](../Verification/Btcd/ScriptVM/README.md#the-fork-route) · [Rung 2 in the repository](#what-rung-2-looks-like-in-the-repository) · [Issue #5](https://github.com/Roasbeef/btclean/issues/5) |
| 3. A reusable RISC-V binary framework | Tooling for proofs over machine code that replaces hand-stepped traces. | The RISC-V model, or proved agreement with the official Sail model. | Designed; not started. | [Issue #7](https://github.com/Roasbeef/btclean/issues/7) |
| 4. btcd RISC-V binary | The linked binary computes the verdict of `ScriptCheck`. | The machine model, plus named Go runtime contracts or an allocation-free kernel. | Not started on the fork. The finality helper and a set of script leaves are checked on the unchanged v0.26.0 ELF. | [Issue #2](https://github.com/Roasbeef/btclean/issues/2) · [Issue #1](https://github.com/Roasbeef/btclean/issues/1) · [RISC-V finality](../Verification/Btcd/RiscV/README.md) |
| 5. Bitcoin Core RISC-V binary | The Core binary computes the verdict of the same rule, with no C++ source logic. | The machine model. | Not started. Until then Core is covered by the transcription proofs and the differential harness. | [Issue #6](https://github.com/Roasbeef/btclean/issues/6) |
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

The parallel-work experiment is [issue #3](https://github.com/Roasbeef/btclean/issues/3). It changes how fast rungs advance, not what they claim.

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

## What rung 2 looks like in the repository

Perennial, pinned at `4b18a8f`, is a direct Lake dependency of btclean. The Go proofs are a separate library that is not a default target: `lake build GoProof` builds everything under `Verification/Btcd/`, and every module under `Verification/Btcd/Txscript/` is included automatically. The default `lake build` builds no Perennial module. The one-time cost is about ten minutes to build Perennial from source per fresh checkout.

One kernel checks the rule and the Go proof together. `wpIsFinalizedTransaction_isLockTimeSatisfied` in `Verification/Btcd/EndToEnd.lean` states that the translated `IsFinalizedTransaction` returns exactly `TxBody.isLockTimeSatisfied` and returns its resources. Its axioms are the standard three, and Perennial's Go-semantics assumptions appear as explicit typeclass parameters.

The Goose translation of the whole spend path of the fork at `9c0c0db` is checked in under `Verification/Btcd/TxscriptGoose/`. It has about 26.8K lines, 251 txscript function bodies and 20 modules. `generate_txscript.py` regenerates it and compares; 38 declarations the generator drops are listed in `TxscriptGoose/Dropped.txt`. Goose rejected nothing. The snapshot is made once, so parallel proofs never regenerate it.

Exactly seven boundary function bodies are absent because they call btcec or secp256k1 (`Ripemd160` had no body until `x/crypto/ripemd160` was added to the translation; it is now proved): `ECDSAPubKeyParses`, `ECDSAVerifyRS`, `SchnorrPubKeyParse`, `SchnorrSignatureParse`, `SchnorrVerify`, `TaprootOutputKey` and `taprootOutputKeyFromTweak`. These are the trusted leaves of [decision D10](../Verification/Btcd/decisions.md#d10--treat-cryptography-as-a-trusted-boundary-for-now). A proof about the engine takes a contract for each as a hypothesis.

The first Script triples are proved. `wpAsBool` shows that `asBool` returns `Script.castToBool`. `wpCheckMinimalDataEncoding` shows the function returns nil exactly when `ScriptNum.IsMinimal` holds. `wpMakeScriptNum` shows agreement with `ScriptNum.read` for `maxLength` up to 8; consensus uses 4 and 5, and the error code is not part of the claim. `wpPushByteArray` is stated with the stack representation predicate `ownStack`.

The representation predicate relates a Go object to a Lean value. Go keeps the top of the stack last and the Lean list is top-first, so `ownStack` states the correspondence once and every stack method is proved against it. Item bytes are owned read-only, because btcd's stack items alias the script buffer and each other and are never written.

The stack methods, the tokenizer and the cryptographic contracts have landed as proved triples: `ScriptTokenizer.Next` against `Token.read` with its loop clients, the Go `parseDERLax` against `Der.parseLax`, and the ECDSA path from one leaf contract. The Go `findAndDelete` is proved against the Lean one, `newTxSigHashes` and the BIP143, Taproot and legacy sighash are proved, and the Taproot commitment verification is proved against `verifyScriptPath`. 64 of the 69 opcode handlers have `HandlerRefines` theorems against the rule (counted as the `refines_opcode…` theorems under `Verification/Btcd/Txscript/`), and the five signature opcodes have Go-level refinement theorems in the legacy, witness v0 and tapscript modes, under stated preconditions. On top of them: the dispatch switch, `executeOpcode`, `Step`, `execute` and `Execute`, `NewEngine`, `verifyWitnessProgram`, and the top-level theorem `newEngine_execute_any`, which says that for a spend meeting the assumptions below the fork's `NewEngine` and `Execute` agree with the Lean `verifyScript` (`newEngine_execute_any_scriptCheck`: with `scriptCheck`).

The theorem assumes, and does not prove: the cryptographic contracts of `ScriptCryptoContracts`; the standard-library and package-state facts of `ExecHyps` that have no proof (the SHA-256 digest object, `encoding/binary.Write`, `chainhash.DoubleHashRaw`, the `wire/v2` workers, `getStack`, `wire.VarIntSerializeSize`, array equality, the signature cache method, package initialisation including the opcode tables, and the lock-time threshold constant); caller facts (the previous-output fetcher, the hash cache, the spent amount, the previous outputs resolved); the flag conditions (the policy bits clear, the witness bit only with the P2SH bit); and size bounds. Since fork commit `9c971df` (`24e83b1` before the fork was rebased) the engine checks the top stack element before verifying a witness program, as BIP 141 and the rule do, so the theorem makes no assumption about a recorded program that reads as false. It is a partial-correctness statement, and the loop and the top-level theorems are not stated with MINIMALDATA on, though the handler, dispatch and `executeOpcode` layers have accept-only forms for it. The list with the exact hypotheses is in the [proof guide](../Verification/Btcd/README.md#the-go-source-statement). Next for rung 2: discharge those assumptions ([issue #10](https://github.com/Roasbeef/btclean/issues/10)). Next after that: the binary rung ([issue #7](https://github.com/Roasbeef/btclean/issues/7)). [Engine guide](../Verification/Btcd/Txscript/Engine/README.md) · [Go proof setup](../Verification/Btcd/README.md#one-kernel-for-the-rule-and-the-go-proof) · [End-to-end theorem](../Verification/Btcd/EndToEnd.lean) · [Snapshot](../Verification/Btcd/TxscriptGoose.lean) · [Left out](../Verification/Btcd/TxscriptGoose/Dropped.txt) · [Issue #9](https://github.com/Roasbeef/btclean/issues/9)

## What writing the contracts is for

A contract for a boundary function states exactly which inputs it accepts and which it rejects, written against an independent reading of the specification. Stating one is therefore a check of the implementation against that specification, not only a step towards the engine proof.

Writing the accept and reject contracts for the Schnorr and Taproot functions was such a check. Where the library and BIP340 or BIP341 differed, the fork was aligned with the specification so that the theorem can be stated without exceptions. The fork's boundary checks the BIP340 range of `s` itself (`ef77b52`), and the Taproot output-key computation applies BIP341's range check on the TapTweak (`ebe90b4`). Behaviour is aligned with the specification; see the fork commits. [Decision D14](../Verification/Btcd/decisions.md#d14--align-the-fork-with-the-bips-where-the-library-differs) · [Lab notebook](../Verification/Btcd/log.md#2026-11-29--the-complete-rule-the-fork-corpus-and-one-kernel)

## How Goose and Perennial connect Go to the rule

Goose translates Go source to a GooseLang term. For the finality helper that term is checked in as `Verification/Btcd/BtcdGoose.lean` and regenerated by `check.sh`, which compares the output to the snapshot. Perennial supplies the semantics of GooseLang and a separation logic over it.

`Verification/Btcd/Proof.lean` proves a triple about the translated function. Its result is a plain Lean function, defined in `BtcLean/Impl/Btcd/Finality.lean`. `BtcLean/Impl/Btcd/Refinement.lean` then proves that this function equals the consensus predicate. Chaining the two gives the Go function's result in terms of the Bitcoin rule.

Perennial's ordinary weakest precondition gives partial correctness: the postcondition holds if the call returns. Termination is argued separately, as the finality proof does for its input loop with a decreasing measure. The same shape is the plan for the engine, with `ScriptCheck` in place of the finality predicate. A spike on November 29, 2026 found that Goose translates all of `txscript/v2` v2.0.0 with no errors but rejects the two secp256k1 packages, which motivated the fork refactors. [Source proof](../Verification/Btcd/README.md) · [Spike result](../Verification/Btcd/log.md#2026-11-29--goose-spike-and-the-strategy-change) · [Generated helper](../Verification/Btcd/BtcdGoose.lean) · [Shared contract](../BtcLean/Impl/Btcd/Finality.lean) · [Equality to the rule](../BtcLean/Impl/Btcd/Refinement.lean)

For what a triple states and how triples compose, with the `asBool` proof as the worked example, see [Reading a triple](triples.md).

## Bitcoin Core and C++

There is no Lean program logic for C++, and the plan does not build one. Today Core is covered in two ways. The transcription proofs under `BtcLean/Impl/BitcoinCore/` restate Core algorithms in Lean and prove them against the specification. The differential harness compares Core and the Lean rule on finite inputs; those are test results, not proofs.

The later rung proves a Core RISC-V binary directly against the same Lean rule. It needs the binary framework and no C++ semantics. One possible intermediate rung is LLVM IR as a shared layer for Clang and TinyGo output. That is an open evaluation. [Issue #6](https://github.com/Roasbeef/btclean/issues/6) · [Core transcriptions](../BtcLean/Impl/README.md)

## The binary framework

The existing binary proofs cost about 16 Lean lines per instruction, about 650 steps in about 11.7K lines, and they are tied to the offsets of one build. A framework should lower that cost and remove the tie. It has seven components.

1. The official Sail RISC-V model, or proved agreement with it, with faulting memory, so that an invalid access is a modeled outcome and not an assumption.
2. A symbolic-execution tactic that steps straight-line code without a hand-written step lemma per instruction.
3. Separation-style memory reasoning with a frame rule, so a proof about one region carries over when other memory changes.
4. Per-symbol function contracts, so a caller proof uses a callee's contract and not its instructions.
5. A loop rule with an invariant and a measure, which also gives finite return.
6. Layout-independent statements, so a rebuild moves addresses without invalidating the claim.
7. A named list of Go runtime contracts, to be proved or trusted explicitly.

The aim is fewer lines per instruction, general contracts instead of single paths, and rebuilds that recheck instead of rewrite. The work is tracked in [issue #7](https://github.com/Roasbeef/btclean/issues/7). [RISC-V architecture guide](../Verification/Btcd/RiscV/architecture.md) · [ISA models](isa-models.md)
