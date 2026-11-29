# Current handoff

[Code tour](code-tour.md) · [Wiki index](../wiki/) · [Verification ladder](../wiki/verification-ladder.md) · [ISA models](../wiki/isa-models.md)

Updated November 29, 2026 on branch `ccr-5951c268-m40tlj`. The plan is a [ladder](../wiki/verification-ladder.md): an independent Lean `ScriptCheck`, then a Go-source proof that a btcd fork returns the same verdict, then binary proofs against the same rule. The earlier route, an instruction-level proof of the unchanged btcd ELF, led into the Go runtime and is now a later rung. Its checked leaves remain and are listed below.

Landed on the branch for the independent rule: script numbers, SHA-1, RIPEMD-160 and HASH160, secp256k1 with key parsing and BIP340 Schnorr verification (all 19 official BIP340 vectors pass), and the legacy and BIP143 signature hashes (all 500 rows of Core's `sighash.json` and every BIP143 example agree). In progress and not landed: the interpreter core (Core's `EvalScript`, parametric in signature checking), ECDSA with strict and lax DER, and the BIP341 signature message and Taproot commitment. Not started: the spend modes that compose everything into one `ScriptCheck`.

In flight on the fork: `roasbeef/btcd`, branch `script-verify`, based on v0.26.0. Ten refactors prepare it for Goose and Perennial. Steps 1 to 4 are committed and pushed; 5 to 10 are in progress. The Lean toolchain migration to Perennial's version is on a separate branch and is not yet merged. [Fork route](../Verification/Btcd/ScriptVM/README.md#the-fork-route) · [Decisions D7 to D13](../Verification/Btcd/decisions.md#d7--write-the-independent-rule-before-extending-machine-proofs)

The unchanged-ELF proofs target the RISC-V binary whose digest starts with `58bdb794`. The hash, Go version, target settings and replay command are in the [artifact guide](../Verification/Btcd/RiscV/README.md). The pinned scanner has entry-to-RET theorems for empty slices, a first-group success hit, and the singleton `0x54` collision miss. A clean archive of `a29ad4d` rebuilt the ELF and passed the root gates, nine mutation controls, 178 complete one-byte scanner cases and nine native Bitcoin Core/btcd spends. The insertion, typed-copy and write-barrier flush leaves continue in the [Script VM proof map](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) and the [Typed-copy return](../BtcVerified/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean). They are not on the critical path of the ladder.

The [lab notebook](../Verification/Btcd/log.md#2026-11-29--probing-the-opcode-map) records the latest instruction and memory checks. The [Go source proof](../Verification/Btcd/README.md) has its own toolchain and replay.

## Reading order

1. The [verification ladder](../wiki/verification-ladder.md) gives the overall plan and what each rung trusts. The [consensus verification roadmap](../reports/Bitcoin%20consensus%20verification%20roadmap.md) explains the shared Lean rule, the role of Goose and the separate obligations for each binary and architecture.
2. The [Script VM wiki](../Verification/Btcd/ScriptVM/README.md) follows one spend from the intended interface down to the handler and tokenizer proofs.
3. The [RISC-V architecture guide](../Verification/Btcd/RiscV/architecture.md) describes how the theorem fetches authenticated instructions and where the ISA, memory and ABI assumptions enter.
4. The [decision register](../Verification/Btcd/decisions.md) gives the reasons behind the current scope. The [lab notebook](../Verification/Btcd/log.md) contains the dated experiments and counterexamples.

## Where the proof stands

| Area | Latest evidence | What the caller still owes |
| --- | --- | --- |
| Script numbers and hashes | Script numbers, SHA-1, RIPEMD-160 and HASH160 are defined and checked against vectors. [Script numbers](../BtcVerified/Script/README.md#script-numbers) · [Hashes](../BtcVerified/Crypto/README.md#sha-1-ripemd-160-and-hash160) | Use them from the interpreter core, which is in progress. |
| secp256k1 and BIP340 | Curve, key parsing and BIP340 verification are defined; all 19 official BIP340 vectors pass. [Curve spec](../BtcVerified/Crypto/README.md#btcverifiedsecp256k1) | The group law, closure of addition and scalar multiplication, and primality of the field and group orders are not proved ([issue #5](https://github.com/Roasbeef/btc-verified/issues/5)). ECDSA and BIP341 are in progress. |
| Legacy and BIP143 sighashes | Both digests are defined with their binding theorems; all 500 rows of Core's `sighash.json` and every BIP143 example agree. [Sighashes](../BtcVerified/Script/README.md#legacy-and-segwit-v0-signature-hashes) | BIP341 and the Tapscript extension are in progress. |
| Absolute finality | Goose/Perennial checks the translated Go helper. Lean also checks finite return of the optimized RISC-V function, including Unix seconds and its input loop. [Source proof](../Verification/Btcd/README.md) · [Binary proof](../BtcVerified/Impl/Btcd/RiscV/Proof.lean) | Supply the transaction, height and clock selected by the active consensus rules. |
| Script token framing | The raw reader partitions consumed and remaining bytes. The linked tokenizer returns false on sticky error or exhaustion. A live call selects the correct width for all 256 bytes. For `02 aa bb`, a composed theorem follows the disabled-barrier path from the represented width branch through record and payload publication to a true return. Entry reads and separation imply its post-store flag, width and saved-return values. [Reader](../BtcVerified/Script/Token.lean) · [Direct push](../BtcVerified/Impl/Btcd/RiscV/TokenizerDirectReadbacks.lean) | Bridge the final heap to `Token.read`; finish enabled-barrier publication and malformed paths. |
| Tapscript success scan | Lean proves the independent scan rule. The pinned scanner returns false for every represented empty slice. From scanner entry through RET, it also proves a first-group success hit and a colliding one-byte miss. The 87 initializer bytes have exactly BIP342 membership. Separate insertion prefixes reach +604; a composed suffix reaches the first key-copy call. The first guest byte-copy path and its `runtime.typedmemmove` return are proved. [Rule, machine proofs and replay](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) | Prove the wrapper and `mapassign` returns and remaining insertion effects, resulting table invariant, arbitrary candidate and group retries, remaining tokenizer paths, and full nonempty loop. |
| One-byte tokens | Lean follows the call from entry through RET with the barrier disabled or with 24 bytes available. The enabled theorem composes both returns and checks the outgoing script and buffer metadata under heap separation. Unicorn exercised all 178 opcodes in three settings. [Theorems, conditions and replay](../Verification/Btcd/ScriptVM/README.md#one-byte-returns-and-gos-write-barrier) | The ordinary callback reaches the buffer processor with g.m.p. Separate theorems reach its cursor reset, shading branch and zero-word exit call; prove the batch callee, nonzero pointer processing, flush return and reservation retry. |
| Execution | The executed code-separator handler records the byte offset and, under Tapscript, the opcode ordinal. [Handler](../BtcVerified/Impl/Btcd/RiscV/CodeSeparator.lean) | Prove the record-byte and handler-pointer loads, reach the handler from dispatch with the right condition state and consume its positions in the correct signature message. |
| Full spend check | The per-input `ScriptCheck` type exists. Token, success-scan, code-separator, Boolean and script-number rules and the signature hashes are checked. The interpreter core is in progress; no complete verdict exists. The layers are listed in the [VM roadmap](../Verification/Btcd/ScriptVM/README.md#building-the-independent-verdict). | Finish the interpreter, ECDSA and BIP341; build the spend modes; replay Core's `script_tests.json`; then prove the fork, and later the binaries, return the same verdict. |

## What to do next

1. Finish the interpreter core, an independent specification of the behaviour of Core's `EvalScript`, parametric in signature checking. Finish ECDSA with strict and lax DER, and the BIP341 signature message and Taproot commitment.
2. Write the spend modes: legacy, P2SH, SegWit v0, Taproot key path and Tapscript, and the upgrade paths, composed into one `ScriptCheck`.
3. Replay Core's `script_tests.json` against the Lean rule and record the results in the [lab notebook](../Verification/Btcd/log.md).
4. Finish fork steps 5 to 10 on `roasbeef/btcd` branch `script-verify`, each with its equivalence test and the `script_tests.json` replay kept green. [Fork route](../Verification/Btcd/ScriptVM/README.md#the-fork-route)
5. Merge the Lean toolchain migration to Perennial's version, now on a separate branch, so one kernel checks the rule and the Go proof. [D12](../Verification/Btcd/decisions.md#d12--move-to-perennials-lean-toolchain)
6. Write the representation relation between Go heap objects and the Lean spend inputs, and the first Perennial triples for the engine.
7. Build the RISC-V binary framework. [Issue #7](https://github.com/Roasbeef/btc-verified/issues/7)

`lake lint` currently fails on one declaration that predates this work, `Bytes.length_val` in [`Serialize/Bytes.lean`](../BtcVerified/Serialize/Bytes.lean), which the `simpNF` linter reports as provable by `simp`. Fix it with the toolchain migration.

## Decisions and extensions

The [decision register](../Verification/Btcd/decisions.md) records the rationale,
the consequences for subsequent proofs, and evidence that would justify revisiting
a choice. Keep old entries when a choice changes and link to its successor.
The [two-track Script spend issue](https://github.com/Roasbeef/btc-verified/issues/4)
tracks the independent Lean verdict and the proofs about btcd. The
[Loom pilot](https://github.com/Roasbeef/btc-verified/issues/3) measures
parallel proof packets before increasing concurrency.

| Extension | Relationship to the current goal | Evidence needed to pursue it |
| --- | --- | --- |
| Reusable Go verification tooling | The Go contract and linked proof skills already run in this fork. | A second real Go target should identify the reusable semantic or tooling requirement and replay it independently of Bitcoin. |
| ARM64, x86-64 and Bitcoin Core binaries | Each implementation/ISA pair has its own compiled code and ABI. The Lean consensus rule can be shared. Core is proved directly against the Lean rule, without a C++ source logic. | Pin each additional executable and prove its actual reachable instructions and frame against the same rule. [Target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Ladder](../wiki/verification-ladder.md) |
| LLVM IR as a shared layer | Clang and TinyGo output could share one proof layer between Core and an allocation-free btcd kernel. | An evaluation of what the IR semantics would cost and trust, compared with proving binaries directly. [Issue #6](https://github.com/Roasbeef/btc-verified/issues/6) |
| Verified cryptography behind the boundary | The fork's Go proof assumes a small set of byte-slice cryptographic functions return what their Lean specifications say. | A verified or checked implementation for each function, or a proof of the Go one against the curve specification. [Issue #5](https://github.com/Roasbeef/btc-verified/issues/5) |
| RISC-V binary framework | Replaces hand-stepped traces with a model, symbolic execution, a frame rule, function contracts, a loop rule and layout-independent statements. | A reduction in Lean lines per instruction on a real path, and one claim that survives a rebuild. [Issue #7](https://github.com/Roasbeef/btc-verified/issues/7) · [Ladder](../wiki/verification-ladder.md#the-binary-framework) |
| Serialized block transition | It composes the per-input spend rule with transaction, UTXO and chain-context checks. | Specify canonical input decoding, activation history and state updates, then prove all call sites supply the spend rule’s preconditions. [Block boundary](../Verification/Btcd/ScriptVM/README.md) |
| Upstream proof leaves | The roadmap inventories upstream candidate PRs, including the two BIP68 leaves. | Refresh each PR against the fork's base and rerun its build before using its declarations. [Recorded candidates](../reports/Bitcoin%20consensus%20verification%20roadmap.md#follow-finality-into-block-validation) |
| Static btcd verifier pilot | The fork's static OP_SUCCESS table (refactor 3) removes the scanner's map initialization and lookup path. Pointer writes, dynamic stacks, interfaces and caches remain in the spend path until the later refactors land. A modified fork gets its own ELF identity and instruction proof. | Prove the table agrees for all 256 bytes, rebuild and authenticate the new ELF, and compare reachable runtime calls before changing more of the VM. [Pilot issue](https://github.com/Roasbeef/btc-verified/issues/2) · [Artifact rule](../Verification/Btcd/decisions.md#d2--share-the-bitcoin-rule-and-verify-each-executable) |

## How to verify and update

Run from the repository root. The artifact replay rebuilds the executable and
authenticates code and data. The project gates check Lean and the historical
block fixture. The Unicorn commands and negative controls are in the
[VM replay guide](../Verification/Btcd/ScriptVM/README.md).

```sh
go -C Verification/Btcd/RiscV run ./replay
lake build
lake test
lake lint
lake exe module-audit
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./negative "$elf"
GOWORK=off go -C Verification/Btcd/ScriptVM/opsuccess run -mod=readonly .
```

At each proof milestone update the affected row, its baseline, evidence and next
acceptance check. Add dated measurements and counterexamples to the
[lab notebook](../Verification/Btcd/log.md). Keep the implementation map and
replay details in the [proof wiki](../Verification/Btcd/ScriptVM/README.md).
This handoff follows Loom's convention of recording the baseline for each
changed area and linking to its evidence. [Loom handoff at the inspected revision](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/next.md)
