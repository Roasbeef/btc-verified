# Current handoff

[Code tour](code-tour.md) · [Wiki index](../wiki/) · [ISA models](../wiki/isa-models.md)

Updated November 28, 2026 on [`bitcoin-isa-proofs`](https://github.com/Roasbeef/btc-verified/tree/bitcoin-isa-proofs). The target is the full input-spend verdict
from production btcd's `NewEngine` and `Execute` for mainnet consensus rules
through Taproot. The RISC-V ELF digest starts with `58bdb794`. The hash, Go
version, target settings and replay command are in the [artifact guide](../Verification/Btcd/RiscV/README.md).

The one-byte return proof covers a disabled barrier or a buffer with room for three pointers. On a short buffer the reservation saves 23 registers and reaches the flush. Starting at the flush entry, a positive signed `m.dying` resets the cursor and returns to the caller. A nonpositive value reaches the linked system-stack routine with the callback descriptor and return address in place. Lean now follows each of the three system-stack routes to the callback and the callback to the buffer processor. Processing the queued pointers and returning through the reservation retry remain open. [Discard return](../BtcVerified/Impl/Btcd/RiscV/FlushDiscard.lean#L87) · [System-stack call](../BtcVerified/Impl/Btcd/RiscV/FlushSystemStack.lean#L49)

The [lab notebook](../Verification/Btcd/log.md#2026-11-28--tapscript-success-scan-and-system-stack-switch) records the latest instruction and memory checks. The [Go source proof](../Verification/Btcd/README.md) has its own toolchain and replay.

## Reading order

1. The [consensus verification roadmap](../reports/Bitcoin%20consensus%20verification%20roadmap.md) explains the shared Lean rule, the role of Goose and the separate obligations for each binary and architecture.
2. The [Script VM wiki](../Verification/Btcd/ScriptVM/README.md) follows one spend from the intended interface down to the handler and tokenizer proofs.
3. The [RISC-V architecture guide](../Verification/Btcd/RiscV/architecture.md) describes how the theorem fetches authenticated instructions and where the ISA, memory and ABI assumptions enter.
4. The [decision register](../Verification/Btcd/decisions.md) gives the reasons behind the current scope. The [lab notebook](../Verification/Btcd/log.md) contains the dated experiments and counterexamples.

## Where the proof stands

| Area | Latest evidence | What the caller still owes |
| --- | --- | --- |
| Absolute finality | Goose/Perennial checks the translated Go helper. Lean also checks finite return of the optimized RISC-V function, including Unix seconds and its input loop. [Source proof](../Verification/Btcd/README.md) · [Binary proof](../BtcVerified/Impl/Btcd/RiscV/Proof.lean) | Supply the transaction, height and clock selected by the active consensus rules. |
| Script token framing | The raw reader partitions consumed and remaining bytes. The linked tokenizer returns false on sticky error or exhaustion. A live call selects the correct width for all 256 bytes. [Reader](../BtcVerified/Script/Token.lean) · [Linked lookup](../BtcVerified/Impl/Btcd/RiscV/TokenizerLookup.lean) | Establish the initialized table pointer, mapping and adequate stack at the production caller. |
| Tapscript success scan | Lean proves which prefix of any raw script reaches a success opcode, exhaustion or a malformed token. The linked version-zero constructor returns its initialized value. The scanner passes the opcode to the runtime lookup and checks the low result byte. [Rule, machine proofs and replay](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) | Prove the inline tokenizer copy, all Next paths, the initialized map and lookup, then compose the scan loop under the signed length bound. |
| One-byte tokens | Lean follows the call from entry through RET with the barrier disabled or with 24 bytes available. The enabled theorem composes both returns and checks the outgoing script and buffer metadata under heap separation. Unicorn exercised all 178 opcodes in three settings. [Theorems, conditions and replay](../Verification/Btcd/ScriptVM/README.md#one-byte-returns-and-gos-write-barrier) | The ordinary callback reaches the buffer processor with g.m.p. Prove its heap effects, return, and progress of the reservation retry. |
| Execution | The executed code-separator handler records the byte offset and, under Tapscript, the opcode ordinal. [Handler](../BtcVerified/Impl/Btcd/RiscV/CodeSeparator.lean) | Prove the record-byte and handler-pointer loads, reach the handler from dispatch with the right condition state and consume its positions in the correct signature message. |
| Full spend check | The per-input interface, historical spend modes and final theorem obligations are recorded in the [VM roadmap](../Verification/Btcd/ScriptVM/README.md). | Constructor rejection, dispatch, termination, signatures, resource checks and the final per-spend equivalence remain open. |

## What to do next

1. Finish the one-byte path across Go's write barrier. The next acceptance check is a theorem from represented entry through RET for a short buffer. It must account for the flush, retry progress and caller-visible memory. Exercise disabled, exact-fit and flush cases independently.
2. Prove the direct- and length-prefixed push paths. Check each successful byte partition and each truncated-prefix/payload error against `Token.read`, including sticky errors on later calls.
3. Connect the tokenizer to per-version dispatch and executed/disabled conditionals. The acceptance case for `OP_CODESEPARATOR` distinguishes the ordinal from the byte index and an executed separator from a skipped one.
4. Extend the result through spend modes, sighashes and cryptographic operations. The final gate is finite success or rejection of the production constructor/execute path, with the same verdict as the independent Lean rule and a checked frame. [Milestones and full gate](../Verification/Btcd/ScriptVM/README.md#milestones-and-acceptance)

## Decisions and extensions

The [decision register](../Verification/Btcd/decisions.md) records the rationale,
the consequences for subsequent proofs, and evidence that would justify revisiting
a choice. Keep old entries when a choice changes and link to its successor.

| Extension | Relationship to the current goal | Evidence needed to pursue it |
| --- | --- | --- |
| Reusable Go verification tooling | The Go contract and linked proof skills already run in this fork. | A second real Go target should identify the reusable semantic or tooling requirement and replay it independently of Bitcoin. |
| Linux/amd64 and Bitcoin Core binaries | Each implementation/ISA pair has its own compiled code and ABI. The Lean consensus rule can be shared. | Pin each additional executable and prove its actual reachable instructions and frame against the same rule. [Target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) |
| Serialized block transition | It composes the per-input spend rule with transaction, UTXO and chain-context checks. | Specify canonical input decoding, activation history and state updates, then prove all call sites supply the spend rule’s preconditions. [Block boundary](../Verification/Btcd/ScriptVM/README.md) |
| Upstream proof leaves | The roadmap inventories upstream candidate PRs, including the two BIP68 leaves. | Refresh each PR against the fork's base and rerun its build before using its declarations. [Recorded candidates](../reports/Bitcoin%20consensus%20verification%20roadmap.md#follow-finality-into-block-validation) |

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
```

At each proof milestone update the affected row, its baseline, evidence and next
acceptance check. Add dated measurements and counterexamples to the
[lab notebook](../Verification/Btcd/log.md). Keep the implementation map and
replay details in the [proof wiki](../Verification/Btcd/ScriptVM/README.md).
This handoff follows Loom's convention of recording the baseline for each
changed area and linking to its evidence. [Loom handoff at the inspected revision](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/next.md)
