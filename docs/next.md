# Current handoff

[Code tour](code-tour.md) · [Wiki index](../wiki/) · [Verification ladder](../wiki/verification-ladder.md) · [ISA models](../wiki/isa-models.md)

Updated December 1, 2026 on `master`. The section [Status on December 1](#status-on-december-1-2026) is current; where the older paragraphs below disagree with it, it wins. The plan is a [ladder](../wiki/verification-ladder.md): an independent Lean `ScriptCheck`, then a Go-source proof that a btcd fork returns the same verdict, then binary proofs against the same rule. The earlier route, an instruction-level proof of the unchanged btcd ELF, led into the Go runtime and is now a later rung. Its checked leaves remain and are listed below.

Rung 1 is complete as a specification. The independent Lean `ScriptCheck` is built from script numbers, SHA-1, RIPEMD-160 and HASH160, secp256k1 with key parsing and BIP340 verification, ECDSA with strict (BIP66) and lax DER parsing, the legacy, BIP143 and BIP341 signature hashes with the BIP342 extension and the Taproot script-path commitment, the interpreter core, and the spend modes with `scriptCheck (flags : Flags) : ScriptCheck`. The complete rule agrees with Bitcoin Core v28.0 data: 1,207 of 1,207 rows of `script_tests.json` (verdict and error name, the 457 policy-flag rows included), 120 of 120 rows of `tx_valid.json` (with Core's maximal- and minimal-flags checks), 84 of 84 script-decided rows of `tx_invalid.json`, and 4,136 of 4,136 checks over all 2,244 entries of `script_assets_test.json`. The build keeps a 22-entry asset sample; the full asset run is manual. The 9 `BADTX` rows of `tx_invalid.json` fail `CheckTransaction`, a non-script rule, and are out of scope. The spend-modes leaf is merged, and the full build, the axiom audit, the module audit and `lake test` pass on Lean 4.34.1. What remains before the complete Core v28.0 script rule can be claimed is tracked in [issue #20](https://github.com/Roasbeef/btclean/issues/20); the open curve obligations are in [issue #5](https://github.com/Roasbeef/btclean/issues/5).

Rung 2 is under way. The repository is on Lean 4.34.1 with mathlib v4.34.1, and Perennial (`4b18a8f`) is a Lake dependency; the Go proofs are the non-default library `GoProof`. One kernel checks the finality rule together with its Go proof. The fork is `roasbeef/btcd` branch `script-verify`, based on upstream btcd master at `2c467023` (November 23, 2026). A verdict corpus test records all 6,735 spends of Core's script vectors and the Taproot reference tests against a golden file from untouched v0.26.0. The Goose snapshot of the whole spend path is checked in at fork commit `9c971df`. Where writing the contracts showed the library to differ from the specification, the fork follows the specification: BIP340 and BIP341 at the crypto boundary, Bitcoin Core's lax DER parser for signature parsing, and Core's `FindAndDelete` for signature removal ([register](../Verification/Btcd/findings.md)).

Proved against the translated source (statements in the tree; this update ran no build): the stack methods; the tokenizer, `Next` against `Token.read` with its loop clients; the Go `parseDERLax` equal to the Lean `Der.parseLax` for every input, and the ECDSA path from one leaf contract; the hash-cache helpers, the BIP143, Taproot and legacy sighashes (all hash types) and `newTxSigHashes`; the Go `findAndDelete` equal to the Lean one; the Taproot commitment verification and the key-path verifier; `HandlerRefines` theorems for 64 of the 69 opcode handlers and `SigHandlerRefines` theorems for the five signature opcodes in the legacy, witness v0 and tapscript modes; accept-only forms of the handler, dispatch and `executeOpcode` theorems with MINIMALDATA on; `dispatchOpcode`, `executeOpcode`, `Step`, `execute` and `Execute`; `NewEngine` (`wpNewEngine`) and `verifyWitnessProgram`; and the Go-source statement itself, `newEngine_execute_any`: for a spend meeting its stated assumptions, the fork's `NewEngine` either returns an error and the Lean `verifyScript` fails the spend, or returns an engine on which `Execute` returns `nil` exactly when `verifyScript` accepts, for legacy, P2SH, native and nested witness v0, Taproot key and script path, and witness versions without rules; `newEngine_execute_any_scriptCheck` is the same against `scriptCheck`. The assumptions are listed in the [proof guide](../Verification/Btcd/README.md#the-go-source-statement) and recorded as findings 18 to 30; the statement is partial correctness. The earlier hypotheses `SliceInt32Semantics`, `SliceInt32LowSemantics`, `VerifyNegSInvariant` and `DoubleHashHContract` no longer exist. [Engine guide](../Verification/Btcd/Txscript/Engine/README.md) · [Signature models](../Verification/Btcd/Txscript/Engine/Sig/README.md) · [Go signature triples](../Verification/Btcd/Txscript/Engine/Sig/Go/README.md) · [Sighash triples](../Verification/Btcd/Txscript/Sighash/README.md) · [FindAndDelete triples](../Verification/Btcd/Txscript/FindAndDelete/README.md) · [Fork route](../Verification/Btcd/ScriptVM/README.md#the-fork-route) · [Go proof setup](../Verification/Btcd/README.md#one-kernel-for-the-rule-and-the-go-proof) · [Rung 2 in the repository](../wiki/verification-ladder.md#what-rung-2-looks-like-in-the-repository) · [Decisions D7 to D16](../Verification/Btcd/decisions.md#d7--write-the-independent-rule-before-extending-machine-proofs)

The unchanged-ELF proofs target the RISC-V binary whose digest starts with `58bdb794`. The hash, Go version, target settings and replay command are in the [artifact guide](../Verification/Btcd/RiscV/README.md). The pinned scanner has entry-to-RET theorems for empty slices, a first-group success hit, and the singleton `0x54` collision miss. A clean archive of `a29ad4d` rebuilt the ELF and passed the root gates, nine mutation controls, 178 complete one-byte scanner cases and nine native Bitcoin Core/btcd spends. The insertion, typed-copy and write-barrier flush leaves continue in the [Script VM proof map](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) and the [Typed-copy return](../BtcLean/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean). They are not on the critical path of the ladder.

The [lab notebook](../Verification/Btcd/log.md#2026-11-29--probing-the-opcode-map) records the latest instruction and memory checks; its [November 30 entries](../Verification/Btcd/log.md#2026-11-30--the-go-source-statement-for-every-spend) record the Go-source landings and counts. The [Go source proof](../Verification/Btcd/README.md) has its own toolchain and replay.

The [register of proof preconditions, assumptions and specification alignments](../Verification/Btcd/findings.md) lists what each proof assumes and where the fork follows a specification. Add an entry there whenever a proof needs a new precondition or a contract cannot be stated.

## Status on December 1, 2026

**Priority order.** (1) Finish the Script rule's evidence and proofs so the complete Core v28.0 script rule can be claimed ([issue #20](https://github.com/Roasbeef/btclean/issues/20)). (2) The Go proofs ([issue #10](https://github.com/Roasbeef/btclean/issues/10)). (3) The binary rung ([issue #7](https://github.com/Roasbeef/btclean/issues/7)). (4) The C++ question ([issue #6](https://github.com/Roasbeef/btclean/issues/6)). LeanScript, including the layertree case study and the machine layer ([issue #14](https://github.com/Roasbeef/btclean/issues/14), [issue #18](https://github.com/Roasbeef/btclean/issues/18)), ranks below the first item.

**Go-source statement.** Two top-level forms, both in the [proof guide](../Verification/Btcd/README.md#the-go-source-statement):

- `newEngine_execute_any` (and `_scriptCheck`): exact, with the policy flags off.
- `Exec.Minimal.newEngine_execute_any` (and `_scriptCheck`): for every flag word, `Execute` returns `nil` only when the Lean consensus rule accepts. The one condition on the word is that the witness bit comes with the P2SH bit.

The node path is proved per input, per transaction and for the block flag word (`wpValidateInput`, `wpValidateTxInputs`, `wpBlockScriptFlags`), with accept-only forms for any flag word and for `StandardVerifyFlags` (`wpValidateInput_standard`, `wpValidateTxInputs_standard`). Previous outputs need not resolve.

**Proved from Go source since November 30:** the opcode table and RIPEMD-160 table initialisation, `binary.Write`, `SerializeNoWitness` and the wire workers, SHA-1 and RIPEMD-160, signature removal and the legacy signature hash inside the loop, the flag word decoding, ECDSA verification (`wpVerify`, `wpECDSAVerifyRS`) and ECDSA key parsing, and the Schnorr key parse, signature parse and verification leaves (`schnorrVerifyContract_of`), all over arithmetic and group contracts (`SecpEcdsaHyps`, `SecpSchnorrHyps`), `FieldVal.IsOdd`, the size bounds from one fact (`TxFits`: serialized size at most `MaxBlockPayload`), `fips140only.Enforced` from the `fips140` setting, `chainhash.DoubleHashRaw`, the concurrent validator (`wpTxValidatorValidate`), witness bit implies P2SH bit from the header timestamp rule (`enforceBIP0016_of_enforceSegWit`), and SHA-256: the generic block function, the digest object and `Sum256` (`sum256Contract_of`, `ScriptCryptoSha256.residual`; not yet wired into `ExecHyps`).

**Lean rule.** All 21 verification flags (`VerifyFlags`, `verifyScriptWith`, `scriptCheckWith`) and the sigop counts are in the rule. An extended interpreter under `BtcLean/Script/Ext/` adds `OP_CAT`, `OP_CHECKSIGFROMSTACK`, `OP_CHECKCONTRACTVERIFY` and part of `OP_TX`, proved conservative.

**LeanScript.** `script compiled` generates the leaf for scalar-state machines of one shape with one generic proof (`ScalarSpec.sound`, `ScalarSpec.complete`). Its own library with a book under [`LeanScript/docs/`](../LeanScript/docs/README.md): conditions, Taproot outputs with signed transaction assembly, state machines with refinement, completeness and lineage, the surface syntax (`policy`, `taproot`, `machine`, `compiled`, `#explain`, `#script`), and the layertree case study (`EXIT_1` at any depth, `JOIN_0`).

**Fork.** `roasbeef/btcd` branch `script-verify` at `28648f33`, on upstream master `2c467023`. The generators and checked-in snapshots pin that commit.

**Work in progress files.** The branch `wip-handoff` has `handoff/README.md` with setup notes for a new machine and unfinished pieces: the free list proof, the `JOINK_2` leaf proof, and the plan for the Taproot output key leaves.

## Reading order

1. The [verification ladder](../wiki/verification-ladder.md) gives the overall plan and what each rung trusts. The [consensus verification roadmap](../reports/Bitcoin%20consensus%20verification%20roadmap.md) explains the shared Lean rule, the role of Goose and the separate obligations for each binary and architecture.
2. The [Script VM wiki](../Verification/Btcd/ScriptVM/README.md) follows one spend from the intended interface down to the handler and tokenizer proofs.
3. The [RISC-V architecture guide](../Verification/Btcd/RiscV/architecture.md) describes how the theorem fetches authenticated instructions and where the ISA, memory and ABI assumptions enter.
4. The [decision register](../Verification/Btcd/decisions.md) gives the reasons behind the current scope. The [lab notebook](../Verification/Btcd/log.md) contains the dated experiments and counterexamples.

## Where the proof stands

| Area | Latest evidence | What the caller still owes |
| --- | --- | --- |
| Script numbers and hashes | Script numbers, SHA-1, RIPEMD-160 and HASH160 are defined and checked against vectors. [Script numbers](../BtcLean/Script/README.md#script-numbers) · [Hashes](../BtcLean/Crypto/README.md#sha-1-ripemd-160-and-hash160) | Nothing further for the rule; the Go side must prove its translation agrees ([issue #9](https://github.com/Roasbeef/btclean/issues/9) lists follow-ups). |
| secp256k1, BIP340 and ECDSA | Curve, key parsing, BIP340 verification and ECDSA with strict and lax DER are defined; all 19 official BIP340 vectors and 66 Wycheproof rows pass, and consensus accepts both `s` and `n - s` (proved). [Curve spec](../BtcLean/Crypto/README.md#btcleansecp256k1) · [ECDSA](../BtcLean/Crypto/README.md#ecdsa-verification-and-der-signature-parsing) | The group law, closure of addition and scalar multiplication, primality of the field and group orders, and correctness of verification against signing are not proved ([issue #5](https://github.com/Roasbeef/btclean/issues/5)). |
| Legacy and BIP143 sighashes | Both digests are defined with their binding theorems; all 500 rows of Core's `sighash.json` and every BIP143 example agree. [Sighashes](../BtcLean/Script/README.md#legacy-and-segwit-v0-signature-hashes) | Nothing for the rule; the BIP341 message and BIP342 extension are in the next row. |
| BIP341 and Tapscript | The BIP341 signature message with the BIP342 extension and the Taproot script-path commitment are defined; every entry of the BIP341 wallet vectors agrees. [Taproot](../BtcLean/Script/README.md#taproot-signature-message-and-script-path-commitment) | Nothing for the rule. |
| Interpreter | A total `eval` follows Core's `EvalScript` with policy flags off, parametric in a `SignatureChecker`; the 767 `script_tests.json` rows that need only this layer agree on verdict and error name. [Interpreter](../BtcLean/Script/README.md#the-interpreter) | Prove the Go engine returns what `eval` returns. |
| Spend modes and `ScriptCheck` | `verifyScript`, `verifyWitnessProgram`, `SpendContext.signatureChecker` and `scriptCheck (flags : Flags) : ScriptCheck` compose the rule. Against Core v28.0: 1,207 of 1,207 `script_tests.json` rows, 120 of 120 `tx_valid.json`, 84 of 84 script-decided `tx_invalid.json`, 4,136 of 4,136 checks over `script_assets_test.json`. Merged; the full build, audits and `lake test` pass on Lean 4.34.1. | Close the residuals in [issue #20](https://github.com/Roasbeef/btclean/issues/20). |
| Go source triples | Proved: `wpAsBool`, `wpCheckMinimalDataEncoding`, `wpMakeScriptNum`, the stack methods, `wpNext` and its loop clients, `wpParseDERLax`, `wpECDSAVerify`, the hash-cache helpers, `wpCalcWitnessSignatureHashRaw`, `wpNewTxSigHashes`, `wpCalcTaprootSignatureHashRaw`, `wpCalcSignatureHash`, `wpFindAndDelete`, `wpRemoveSignature`, the Taproot commitment verification, `HandlerRefines` for 64 of 69 handlers and `SigHandlerRefines` for the five signature opcodes in each script mode, `wpDispatchOpcode`, `refines_executeOpcode`, `refines_step`, `wpExecute`, `wpNewEngine`, `wpVerifyWitnessProgram`, and `newEngine_execute_any` with `newEngine_execute_any_scriptCheck`; `wpIsFinalizedTransaction_isLockTimeSatisfied` checks the finality rule and Go proof in one kernel. The five signature opcodes have models proved equal to the rule (`checkSig_agrees`, `checkMultiSig_agrees`, `checkSigAdd_agrees`). [Go proofs](../Verification/Btcd/README.md#one-kernel-for-the-rule-and-the-go-proof) · [Engine guide](../Verification/Btcd/Txscript/Engine/README.md) | The theorem assumes: the cryptographic contracts; standard-library and package-state facts (the digest object, `binary.Write`, `DoubleHashRaw`, the `wire/v2` workers, the signature cache method, package initialisation including the opcode tables); the caller facts (fetcher, hash cache, spent amount, previous outputs resolved); the flag conditions (`PolicyOff`, the witness bit only with the P2SH bit); the size bounds; and a condition on a recorded witness program that reads as false (a 32-byte version 1 program under the TAPROOT flag reads as true; for a version 0 program, the hashes of the witness's last element read as true). Not proved: termination, and MINIMALDATA on in the loop (accept-only forms exist up to `executeOpcode`). Findings 18 to 30 record the preconditions. |
| Absolute finality | Goose/Perennial checks the translated Go helper. Lean also checks finite return of the optimized RISC-V function, including Unix seconds and its input loop. [Source proof](../Verification/Btcd/README.md) · [Binary proof](../BtcLean/Impl/Btcd/RiscV/Proof.lean) | Supply the transaction, height and clock selected by the active consensus rules. |
| Script token framing | The raw reader partitions consumed and remaining bytes. The linked tokenizer returns false on sticky error or exhaustion. A live call selects the correct width for all 256 bytes. For `02 aa bb`, a composed theorem follows the disabled-barrier path from the represented width branch through record and payload publication to a true return. Entry reads and separation imply its post-store flag, width and saved-return values. [Reader](../BtcLean/Script/Token.lean) · [Direct push](../BtcLean/Impl/Btcd/RiscV/TokenizerDirectReadbacks.lean) | Bridge the final heap to `Token.read`; finish enabled-barrier publication and malformed paths. |
| Tapscript success scan | Lean proves the independent scan rule. The pinned scanner returns false for every represented empty slice. From scanner entry through RET, it also proves a first-group success hit and a colliding one-byte miss. The 87 initializer bytes have exactly BIP342 membership. Separate insertion prefixes reach +604; a composed suffix reaches the first key-copy call. The first guest byte-copy path and its `runtime.typedmemmove` return are proved. [Rule, machine proofs and replay](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) | Prove the wrapper and `mapassign` returns and remaining insertion effects, resulting table invariant, arbitrary candidate and group retries, remaining tokenizer paths, and full nonempty loop. |
| One-byte tokens | Lean follows the call from entry through RET with the barrier disabled or with 24 bytes available. The enabled theorem composes both returns and checks the outgoing script and buffer metadata under heap separation. Unicorn exercised all 178 opcodes in three settings. [Theorems, conditions and replay](../Verification/Btcd/ScriptVM/README.md#one-byte-returns-and-gos-write-barrier) | The ordinary callback reaches the buffer processor with g.m.p. Separate theorems reach its cursor reset, shading branch and zero-word exit call; prove the batch callee, nonzero pointer processing, flush return and reservation retry. |
| Execution | The executed code-separator handler records the byte offset and, under Tapscript, the opcode ordinal. [Handler](../BtcLean/Impl/Btcd/RiscV/CodeSeparator.lean) | Prove the record-byte and handler-pointer loads, reach the handler from dispatch with the right condition state and consume its positions in the correct signature message. |
| Full spend check | The independent Lean verdict `scriptCheck` exists and agrees with Core's vectors (rows above). `newEngine_execute_any_scriptCheck` states, under the assumptions above, that the fork's `NewEngine` and `Execute` return the same verdict. No theorem says a binary does. The layers are listed in the [VM roadmap](../Verification/Btcd/ScriptVM/README.md#building-the-independent-verdict). | Discharge the assumptions of the Go-source statement ([issue #10](https://github.com/Roasbeef/btclean/issues/10)), then prove the binaries. |

## What to do next

The order follows the priority list in the status section.

1. The Script rule's evidence and proofs, so the complete Core v28.0 script rule can be claimed ([issue #20](https://github.com/Roasbeef/btclean/issues/20)). The full `script_assets_test.json` run was last recorded on November 29, 2026 and should be rerun against the current tree.
2. Remaining assumptions of the Go-source statement ([issue #10](https://github.com/Roasbeef/btclean/issues/10)):
   - secp256k1: five of the seven `scriptcrypto` leaves are theorems; the two Taproot output key leaves remain, then `secp.ParsePubKey` from `DecompressY`, primality of the field prime and curve closure (`CurveFacts`, `SchnorrFacts`), then field and scalar arithmetic, the group law, scalar multiplication and the precomputed table. Some dcrd constructs do not translate ([issue #17](https://github.com/Roasbeef/btclean/issues/17)). Curve obligations of the specification are in [issue #5](https://github.com/Roasbeef/btclean/issues/5).
   - SHA-256: wire `ScriptCryptoSha256.residual` into `ExecHyps` and the sighash digest contracts into `SighashResidual`. The remaining facts are that the generic block function is the one executed, the `_K` table initialisation, and `RecordApproved`. The tagged-hash map initialisation is open.
   - The free list (`borrow`, `ret`): a plan and uncompiled work in progress are in `handoff/freelist/` on the branch `wip-handoff`.
   - Node path: the `HashCache` methods (the entry invariant and both ends are proved); `checkBlockScripts` end to end; the deployment-state and chain-parameter facts behind "witness implies P2SH" (`SegwitStateFact`, `SegwitParams`).
   - Termination: no total-correctness logic exists for GooseLang at the Perennial pin (decision D20 has the loop inventory).
3. The binary rung ([issue #7](https://github.com/Roasbeef/btclean/issues/7)).
4. The C++ question: whether to evaluate LLVM IR as a shared layer, or to prove Core's binary directly ([issue #6](https://github.com/Roasbeef/btclean/issues/6)).
5. Pick up the unfinished pieces on the branch `wip-handoff` (free list, `JOINK_2`, Taproot output key plan).
6. LeanScript, ranked below the first item: the machine layer gaps ([issue #18](https://github.com/Roasbeef/btclean/issues/18)), the clause compiler ([issue #16](https://github.com/Roasbeef/btclean/issues/16)), the surface syntax follow-ups ([issue #15](https://github.com/Roasbeef/btclean/issues/15)), the layertree case study ([issue #14](https://github.com/Roasbeef/btclean/issues/14)), and the condition-layer follow-ups ([issue #19](https://github.com/Roasbeef/btclean/issues/19)). The umbrella issue #11 is closed.
7. Not rerun recently: a whole-project `lake lint` (it runs out of memory on a 15 GB machine; modules are linted one at a time, [issue #9](https://github.com/Roasbeef/btclean/issues/9)).

## Decisions and extensions

The [decision register](../Verification/Btcd/decisions.md) records the rationale,
the consequences for subsequent proofs, and evidence that would justify revisiting
a choice. Keep old entries when a choice changes and link to its successor.
The [two-track Script spend issue](https://github.com/Roasbeef/btclean/issues/4)
(closed; superseded by the [ladder](../wiki/verification-ladder.md)) tracked
the independent Lean verdict and the proofs about btcd. The
[Loom pilot](https://github.com/Roasbeef/btclean/issues/3) (closed) measured
parallel proof packets before increasing concurrency.

| Extension | Relationship to the current goal | Evidence needed to pursue it |
| --- | --- | --- |
| Reusable Go verification tooling | The Go contract and linked proof skills already run in this fork. | A second real Go target should identify the reusable semantic or tooling requirement and replay it independently of Bitcoin. |
| ARM64, x86-64 and Bitcoin Core binaries | Each implementation/ISA pair has its own compiled code and ABI. The Lean consensus rule can be shared. Core is proved directly against the Lean rule, without a C++ source logic. | Pin each additional executable and prove its actual reachable instructions and frame against the same rule. [Target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Ladder](../wiki/verification-ladder.md) |
| LLVM IR as a shared layer | Clang and TinyGo output could share one proof layer between Core and an allocation-free btcd kernel. | An evaluation of what the IR semantics would cost and trust, compared with proving binaries directly. [Issue #6](https://github.com/Roasbeef/btclean/issues/6) |
| Verified cryptography behind the boundary | The fork's Go proof assumes a small set of byte-slice cryptographic functions return what their Lean specifications say. | A verified or checked implementation for each function, or a proof of the Go one against the curve specification. [Issue #5](https://github.com/Roasbeef/btclean/issues/5) |
| RISC-V binary framework | Replaces hand-stepped traces with a model, symbolic execution, a frame rule, function contracts, a loop rule and layout-independent statements. | A reduction in Lean lines per instruction on a real path, and one claim that survives a rebuild. [Issue #7](https://github.com/Roasbeef/btclean/issues/7) · [Ladder](../wiki/verification-ladder.md#the-binary-framework) |
| Serialized block transition | It composes the per-input spend rule with transaction, UTXO and chain-context checks. | Specify canonical input decoding, activation history and state updates, then prove all call sites supply the spend rule’s preconditions. [Block boundary](../Verification/Btcd/ScriptVM/README.md) |
| Upstream proof leaves | The roadmap inventories upstream candidate PRs, including the two BIP68 leaves. | Refresh each PR against the fork's base and rerun its build before using its declarations. [Recorded candidates](../reports/Bitcoin%20consensus%20verification%20roadmap.md#follow-finality-into-block-validation) |
| Static btcd verifier pilot | The fork's static OP_SUCCESS table (refactor 3) removes the scanner's map initialization and lookup path. Refactors 4 to 10 are now also committed (switch dispatch, concrete signature verifiers, prevout slice, confined signature cache, preallocated stacks); no rebuilt ELF has been authenticated or measured yet. A modified fork gets its own ELF identity and instruction proof. | Prove the table agrees for all 256 bytes, rebuild and authenticate the new ELF, and compare reachable runtime calls before changing more of the VM. [Pilot issue](https://github.com/Roasbeef/btclean/issues/2) · [Artifact rule](../Verification/Btcd/decisions.md#d2--share-the-bitcoin-rule-and-verify-each-executable) |

## How to verify and update

Run from the repository root. The artifact replay rebuilds the executable and
authenticates code and data. The project gates check Lean and the historical
block fixture. `lake build GoProof` builds the Go proofs; the first build
compiles Perennial from source, about ten minutes on four cores, and the
default `lake build` builds none of it. The Unicorn commands and negative controls are in the
[VM replay guide](../Verification/Btcd/ScriptVM/README.md).

```sh
go -C Verification/Btcd/RiscV run ./replay
lake build
lake test
lake build GoProof
lake lint
lake exe module-audit
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./negative "$elf"
GOWORK=off go -C Verification/Btcd/ScriptVM/opsuccess run -mod=readonly .
```

The build keeps a 22-entry sample of `script_assets_test.json`. The full run
over all 2,244 entries is manual and takes about an hour and a half:

```sh
ulimit -s unlimited; lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean
```

The full `lake lint` runs out of memory on the shared machine; run it module
by module ([issue #9](https://github.com/Roasbeef/btclean/issues/9)).

At each proof milestone update the affected row, its baseline, evidence and next
acceptance check. Add dated measurements and counterexamples to the
[lab notebook](../Verification/Btcd/log.md). Keep the implementation map and
replay details in the [proof wiki](../Verification/Btcd/ScriptVM/README.md).
This handoff follows Loom's convention of recording the baseline for each
changed area and linking to its evidence. [Loom handoff at the inspected revision](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/next.md)
