# Current handoff

[Code tour](code-tour.md) · [Wiki index](../wiki/) · [ISA models](../wiki/isa-models.md)

Updated November 29, 2026 on [`bitcoin-isa-proofs`](https://github.com/Roasbeef/btc-verified/tree/bitcoin-isa-proofs). The target is the full input-spend verdict
from production btcd's `NewEngine` and `Execute` for mainnet consensus rules
through Taproot. The RISC-V ELF digest starts with `58bdb794`. The hash, Go
version, target settings and replay command are in the [artifact guide](../Verification/Btcd/RiscV/README.md).

The pinned scanner has entry-to-RET theorems for empty slices, a first-group success hit, and the singleton `0x54` collision miss. A clean archive of `a29ad4d` rebuilt the ELF and passed the root gates, nine mutation controls, 178 complete one-byte scanner cases and nine native Bitcoin Core/btcd spends. Separate insertion theorems hash a key, select the table at `runtime.mapassign +282`, and follow an all-empty group to +604. A composed suffix reaches the first `typedmemmove` call with lane zero and the original key pointer. The linked wrapper and disabled-barrier runtime body reach `runtime.memmove` with a one-byte size. The first guest insertion takes the proved forward copy path; a new theorem carries that byte through `runtime.typedmemmove` RET to its wrapper. The wrapper and `mapassign` returns and table invariant remain open. [Script VM proof map](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) · [Typed-copy return](../BtcVerified/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean)

The one-byte return proof covers a disabled barrier or a buffer with room for three pointers. On a short buffer the reservation saves 23 registers and reaches the flush. Starting at the flush entry, a positive signed `m.dying` resets the cursor and returns to the caller. A nonpositive value reaches the linked system-stack routine with the callback descriptor and return address in place. Lean follows each of the three system-stack routes to the callback and the callback to the buffer processor. A composed processor theorem reaches the ordinary P cursor reset at +78 after branching on its computed word count; the caller still owes cursor validity. The zero-shading path reaches the shared scan header at +184. Three represented zero words take three finite skip iterations and call linked `runtime.(*gcWork).putObjBatch` at `0x3fba0`. That callee, nonzero pointers, flush return and reservation retry remain open. [Processor through reset](../BtcVerified/Impl/Btcd/RiscV/FlushWorkThroughReset.lean) · [Zero-word exit](../BtcVerified/Impl/Btcd/RiscV/FlushWorkZeroExit.lean) · [System-stack call](../BtcVerified/Impl/Btcd/RiscV/FlushSystemStack.lean#L49)

The [lab notebook](../Verification/Btcd/log.md#2026-11-29--probing-the-opcode-map) records the latest instruction and memory checks. The [Go source proof](../Verification/Btcd/README.md) has its own toolchain and replay.

## Reading order

1. The [consensus verification roadmap](../reports/Bitcoin%20consensus%20verification%20roadmap.md) explains the shared Lean rule, the role of Goose and the separate obligations for each binary and architecture.
2. The [Script VM wiki](../Verification/Btcd/ScriptVM/README.md) follows one spend from the intended interface down to the handler and tokenizer proofs.
3. The [RISC-V architecture guide](../Verification/Btcd/RiscV/architecture.md) describes how the theorem fetches authenticated instructions and where the ISA, memory and ABI assumptions enter.
4. The [decision register](../Verification/Btcd/decisions.md) gives the reasons behind the current scope. The [lab notebook](../Verification/Btcd/log.md) contains the dated experiments and counterexamples.

## Where the proof stands

| Area | Latest evidence | What the caller still owes |
| --- | --- | --- |
| Absolute finality | Goose/Perennial checks the translated Go helper. Lean also checks finite return of the optimized RISC-V function, including Unix seconds and its input loop. [Source proof](../Verification/Btcd/README.md) · [Binary proof](../BtcVerified/Impl/Btcd/RiscV/Proof.lean) | Supply the transaction, height and clock selected by the active consensus rules. |
| Script token framing | The raw reader partitions consumed and remaining bytes. The linked tokenizer returns false on sticky error or exhaustion. A live call selects the correct width for all 256 bytes. For `02 aa bb`, a composed theorem follows the disabled-barrier path from the represented width branch through record and payload publication to a true return. Entry reads and separation imply its post-store flag, width and saved-return values. [Reader](../BtcVerified/Script/Token.lean) · [Direct push](../BtcVerified/Impl/Btcd/RiscV/TokenizerDirectReadbacks.lean) | Bridge the final heap to `Token.read`; finish enabled-barrier publication and malformed paths. |
| Tapscript success scan | Lean proves the independent scan rule. The pinned scanner returns false for every represented empty slice. From scanner entry through RET, it also proves a first-group success hit and a colliding one-byte miss. The 87 initializer bytes have exactly BIP342 membership. Separate insertion prefixes reach +604; a composed suffix reaches the first key-copy call. The first guest byte-copy path and its `runtime.typedmemmove` return are proved. [Rule, machine proofs and replay](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) | Prove the wrapper and `mapassign` returns and remaining insertion effects, resulting table invariant, arbitrary candidate and group retries, remaining tokenizer paths, and full nonempty loop. |
| One-byte tokens | Lean follows the call from entry through RET with the barrier disabled or with 24 bytes available. The enabled theorem composes both returns and checks the outgoing script and buffer metadata under heap separation. Unicorn exercised all 178 opcodes in three settings. [Theorems, conditions and replay](../Verification/Btcd/ScriptVM/README.md#one-byte-returns-and-gos-write-barrier) | The ordinary callback reaches the buffer processor with g.m.p. Separate theorems reach its cursor reset, shading branch and zero-word exit call; prove the batch callee, nonzero pointer processing, flush return and reservation retry. |
| Execution | The executed code-separator handler records the byte offset and, under Tapscript, the opcode ordinal. [Handler](../BtcVerified/Impl/Btcd/RiscV/CodeSeparator.lean) | Prove the record-byte and handler-pointer loads, reach the handler from dispatch with the right condition state and consume its positions in the correct signature message. |
| Full spend check | The per-input `ScriptCheck` type exists, and the independent token, success-scan, code-separator and Boolean rules are checked. No complete interpreter or verdict exists. The required semantic layers and final theorem obligations are recorded in the [VM roadmap](../Verification/Btcd/ScriptVM/README.md#building-the-independent-verdict). | Build the executable rule; then prove constructor rejection, dispatch, termination, signatures, resource checks and the final per-spend equivalence. |

## What to do next

1. Follow the proved `runtime.typedmemmove` return through the linked wrapper and `runtime.mapassign`; prove the remaining insertion writes and table invariant across all 87 keys. Connect the earlier assignment prefix to the composed +604-to-copy theorem, then compose repeated candidates and group retries before carrying the remaining script through `Next`. [Typed-copy return](../BtcVerified/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean) · [Pinned Go table lookup](https://github.com/golang/go/blob/go1.26.11/src/internal/runtime/maps/table.go#L164-L225)
2. Finish the one-byte path across Go's write barrier. The next acceptance check is a theorem from represented entry through RET for a short buffer. It must account for the linked `putObjBatch` call, nonzero buffered pointers, flush return, retry progress and caller-visible memory. Exercise disabled, exact-fit and flush cases independently.
3. Connect the composed direct-push theorem's final heap to the independent `Token.read` result. Prove enabled-barrier and length-prefixed pushes. Check each successful byte partition and each truncated-prefix/payload error against `Token.read`, including sticky errors on later calls.
4. Connect the tokenizer to per-version dispatch and executed/disabled conditionals. The acceptance case for `OP_CODESEPARATOR` distinguishes the ordinal from the byte index and an executed separator from a skipped one.
5. Extend the result through spend modes, sighashes and cryptographic operations. The final gate is finite success or rejection of the production constructor/execute path, with the same verdict as the independent Lean rule and a checked frame. [Milestones and full gate](../Verification/Btcd/ScriptVM/README.md#milestones-and-acceptance)

## Decisions and extensions

The [decision register](../Verification/Btcd/decisions.md) records the rationale,
the consequences for subsequent proofs, and evidence that would justify revisiting
a choice. Keep old entries when a choice changes and link to its successor.
The [two-track Script spend issue](https://github.com/Roasbeef/btc-verified/issues/4)
tracks the independent Lean verdict and the pinned btcd instruction proof. The
[Loom pilot](https://github.com/Roasbeef/btc-verified/issues/3) measures
parallel proof packets before increasing concurrency.

| Extension | Relationship to the current goal | Evidence needed to pursue it |
| --- | --- | --- |
| Reusable Go verification tooling | The Go contract and linked proof skills already run in this fork. | A second real Go target should identify the reusable semantic or tooling requirement and replay it independently of Bitcoin. |
| Linux/amd64 and Bitcoin Core binaries | Each implementation/ISA pair has its own compiled code and ABI. The Lean consensus rule can be shared. | Pin each additional executable and prove its actual reachable instructions and frame against the same rule. [Target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) |
| Serialized block transition | It composes the per-input spend rule with transaction, UTXO and chain-context checks. | Specify canonical input decoding, activation history and state updates, then prove all call sites supply the spend rule’s preconditions. [Block boundary](../Verification/Btcd/ScriptVM/README.md) |
| Upstream proof leaves | The roadmap inventories upstream candidate PRs, including the two BIP68 leaves. | Refresh each PR against the fork's base and rerun its build before using its declarations. [Recorded candidates](../reports/Bitcoin%20consensus%20verification%20roadmap.md#follow-finality-into-block-validation) |
| Static btcd verifier pilot | A fixed OP_SUCCESS table could remove the scanner's map initialization and lookup path. Pointer writes, dynamic stacks, interfaces and caches remain in the spend path. A modified fork gets its own ELF identity and instruction proof. | Prove the table agrees for all 256 bytes, rebuild and authenticate the new ELF, and compare reachable runtime calls before changing more of the VM. [Pilot issue](https://github.com/Roasbeef/btc-verified/issues/2) · [Artifact rule](../Verification/Btcd/decisions.md#d2--share-the-bitcoin-rule-and-verify-each-executable) |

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
