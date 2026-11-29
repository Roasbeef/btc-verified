# Linked RISC-V btcd functions

This directory proves the finality verdict for the Linux/riscv64 btcd symbol
starting at `0x2f0d50`. Instruction fetch and Go data loads share a single
byte-addressed memory. [Architecture and ABI](../../../../Verification/Btcd/RiscV/architecture.md)

Checked claims:

- `readText` and `decodedStep` connect the pinned bytes loaded in memory to
  the machine step at each instruction. [Execution](Execution.lean)
- `read_after_spill`, `Mapped.after` and `InputCells.after` prove that the
  entry spill preserves the executable text and represented data reads. [Go heap](Heap.lean)
- `executesFinality` proves finite return with the machine-word verdict.
  `returns_isLockTimeSatisfied` connects the return register to the existing
  Boolean Bitcoin rule and specifies the final memory. [Return theorems](Proof.lean)

Why it matters: a compiler change can affect signed comparisons, clock
extraction or the range loop even when the source helper is unchanged.
Replaying against the pinned ELF checks exactly which bytes the theorem
covers. [Reproduction and negative controls](../../../../Verification/Btcd/RiscV/README.md)

## Executed OP_CODESEPARATOR

`CodeSeparator.returns_executed` proves that the linked handler returns a nil
error, records the byte offset and conditionally records the Tapscript ordinal.
The memory-frame equality specifies both stores, and the theorem identifies
every preserved register. The handler uses the same instruction-fetch proof
as the finality symbol. [Theorem](CodeSeparator.lean) · [VM goal, ABI and replay](../../../../Verification/Btcd/ScriptVM/README.md)

## Script tokenizer entry

`Tokenizer.reaches_stopping_or_opcode` proves which block the linked
sufficient-stack entry path reaches and specifies its frame.
`stopped_iff_error_or_empty` connects that decision to the remaining script.
`returns_false_of_stopped` follows both stopping paths through the real RET,
including reloading the caller’s PC and restoring its stack pointer.
`advances_ordinal_before_lookup` proves the live path increments the
four-byte opcode position before table lookup. These are the positions the
code-separator handler will later consume.
[Proof](Tokenizer.lean) · [ELF replay, domain and mutation](../../../../Verification/Btcd/ScriptVM/README.md#linked-tokenizer-entry)

## Script opcode width lookup

The tokenizer reads the opcode at its byte cursor and dispatches on the width
stored in a 40-byte record. That width selects the next parsing block.

Checked claims:

- `OpcodeTable.width_eq` relates each of the 256 linked words to the Lean token framing.
- `OpcodeTable.read_of_width_one` proves the parser consumes only the opcode when its width is one.
- `Tokenizer.lookup_selects_width` follows the lookup instructions through the branch.
- `Tokenizer.entry_selects_width` composes that execution with the function prologue
  and proves the ordinal, selected record, branch PC and caller-visible frame.

Why it matters: the parser must choose its next block from the script byte,
including when the ordinal differs from the byte offset. The caller supplies
the initialized table pointer and the mapped length fields.
[Entry-to-branch theorem](TokenizerLookup.lean) · [Runtime assumptions and replay](../../../../Verification/Btcd/ScriptVM/README.md#linked-opcode-lookup)

For the concrete script `02 aa bb`, `Tokenizer.directPushTwo_reaches_payload`
continues from the selected width at `Next+206` to the successful payload
fallthrough at `Next+238`. It checks the two frame stores and exact register
file. A second theorem composes the following two instructions and reaches
`Next+244` after writing cursor three. A third reads the linked barrier flag:
the disabled path reaches `Next+272`, while the enabled path calls the linked
write-barrier trampoline at `0x282080` with the old opcode pointer and return
PC. From the disabled successor, a further local theorem writes the opcode
record and two-byte payload length and capacity, reaching `Next+304`. A second
local theorem writes the payload pointer and reaches the success epilogue at
+340; a third follows that epilogue through RET, returning true. A composed
theorem connects these disabled-barrier segments from the represented width
branch, with exact final memory and restored stack. A further theorem derives
the post-store flag, record-width and saved-return reads from entry values
and separation of the intervening stores. A separate
theorem checks the literal independent `Token.read` result; connecting that
abstract token to final heap readbacks remains open. The compressed shift and
subtract instructions on this path are decoded from the pinned ELF.
[Direct-push prefix](TokenizerDirectPush.lean) · [Barrier choice](TokenizerDirectBarrierChoice.lean) · [Publication and return](TokenizerDirectPublishPrefix.lean) · [Entry readbacks](TokenizerDirectReadbacks.lean) · [ISA model](../../../../wiki/isa-models.md)

## One-byte tokens and Go's write barrier

Starting at the guarded entry of `Next`, the machine produces the selected
opcode record, a nil payload and the next signed cursor. The enabled barrier
calls the linked Go runtime to reserve three pointer words.

Checked claims:

- `Tokenizer.returns_one_of_barrier_disabled` gives the parser result and frame when the flag is zero.
- `WriteBarrier.returns_from_trampoline` follows the trampoline, stub and reservation through RET for a buffer with at least 24 available bytes.
- `Tokenizer.returns_one_of_barrier_room` includes both returns, updated ordinal and cursor, preserved script bytes and buffer metadata under their heap-separation conditions.

Why it matters: another tokenizer step reuses the same backing array and the
Go runtime reuses its buffer cursor. The heap readbacks connect the cell
updates to those next consumers. On a short buffer, the reservation enters the flush routine. See the next section for its first branch.
[Machine proof](TokenizerBarrier.lean) · [Replay and next obligations](../../../../Verification/Btcd/ScriptVM/README.md#one-byte-returns-and-gos-write-barrier)

## Short write-barrier reservations

The reservation advances the buffer cursor only if the three pointer words fit. On the short branch it saves the caller's registers and transfers control to the Go runtime.

Checked claims:

- `WriteBarrier.reaches_flush_of_short` starts at the reservation entry. The machine checks capacity, executes 23 integer spills, calls the ABI thunk, and reaches the flush entry with x1 pointing at the reload sequence. The statement specifies the entire register file and memory.
- `WriteBarrier.selects_flush_path` starts at the flush entry. It allocates a 16-byte frame, reads the signed 32-bit `m.dying` field and selects offset 22 when positive or offset 56 otherwise. It preserves memory outside the return-address spill.

- `WriteBarrier.returns_flush_of_dying` follows the positive path through RET, restoring the caller stack, resetting the buffer cursor and preserving its end.
- `WriteBarrier.reaches_systemStack_of_nonpositive` follows the ordinary flush from entry to the system-stack call and proves the outgoing slot points to a readable callback descriptor.

Why it matters: the normal runtime path prepares to process buffered GC pointers on the system stack. Its effects and progress determine whether the tokenizer can retry the reservation and finish publishing the token. [Proofs](BarrierFlush.lean) · [Runtime path and replay](../../../../Verification/Btcd/ScriptVM/README.md#one-byte-returns-and-gos-write-barrier)

[Discard and return](FlushDiscard.lean) · [Function argument and call](FlushSystemStack.lean)

## Go scheduler stack and GC buffer processor

A full write barrier can call into the scheduler while the tokenizer updates a pointer. The runtime must preserve the user's continuation so tokenization can resume.

- `SystemStack.reaches_callback_on_system_stack` covers the signal and scheduler goroutines. `reaches_callback_on_user_stack` covers saving a user goroutine and dispatching the closure on the scheduler stack. `read_saved_schedule` describes the saved fields.
- `WriteBarrier.Callback.calls_buffer_processor` reaches the linked processor with the active P in x10. `returns_from_processor` and `SystemStack.returns_from_callback` prove the two continuations from their represented post-call states.

`WriteBarrier.Work.reaches_capacity_branch` now follows the linked processor
entry through its 96-byte frame, P probe and buffer cursor read. It reaches
the ordinary successor at +66 when the computed word count is at most 512,
or the oversize successor at +714 above that value. The caller must establish
that P's cursor is valid before treating this count as buffer occupancy. Its
only memory change is the return-PC spill. From the ordinary +66 successor,
another theorem saves two registers on the stack and resets the P-local buffer
cursor at +78. A composed theorem reaches that reset from processor entry
when the computed count is at most 512 and the stated text, stack and P cursor
regions are separate. A local theorem reads the linked global shading byte
from +78 and selects +100 for zero or +124 for nonzero, without further writes.
On the zero-shading path, another local theorem saves the buffer bounds,
initializes the scan registers and reaches the common loop header at +184.
A reusable scan-step theorem skips a zero buffered word. A bounded composition
skips three zero words and reaches the exit branch at +648 without heap writes.
With the zero-shading index, the linked continuation passes its saved bounds
to `runtime.(*gcWork).putObjBatch` at `0x3fba0`, with exact registers and no
further stores. The caller still owes a valid pre-reset cursor; the batch
callee, nonzero pointer processing and reservation retry remain open.
[Work prefix](FlushWorkPrefix.lean) · [Cursor reset](FlushWorkOrdinary.lean) · [Entry through reset](FlushWorkThroughReset.lean) · [Shading branch](FlushWorkShadeBranch.lean) · [Zero-shading path](FlushWorkZeroShade.lean) · [Scan loop](FlushWorkScanFirst.lean) · [Exit call](FlushWorkZeroExit.lean) · [Stack switch](SystemStackDispatch.lean) · [Callback](FlushCallback.lean) · [Restoration](SystemStackRestore.lean)

## Tapscript success scanner

The scanner iterates over token boundaries before Tapscript executes. It can accept a leaf even when later bytes would fail to parse.

- `SuccessScan.calls_constructor` and `SuccessScan.Constructor.returns_initialized` specify the call and the exact initialized tokenizer value returned by the linked code under sufficient stack.
- `SuccessScan.calls_map_with_opcode` follows the current opcode through its one-byte stack slot and the runtime trampoline.
- `SuccessScan.lookup_refines_scan` and `next_stop_refines_scan` relate the return and retry blocks to the independent rule given the current token, membership or stopping evidence.

For an empty slice, the complete scanner theorem executes the constructor, copies all 88 bytes, and follows Next and the scanner through their returns. For a leading one-byte opcode, the linked scanner reaches the real map call. A first matching success key returns true and agrees with the independent scan. The `0x54` collision with resident `0x89` returns false after equality and a second `Next`, agreeing with exhaustion. Both results restore the original caller state and preserve outside-frame reads. [Empty call](SuccessScanEmpty.lean) · [Token to map](SuccessScanTokenCall.lean) · [Success hit](SuccessScanOneHit.lean) · [Collision miss](SuccessScanCollision.lean) · [Cross-checks](../../../../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan)

## Looking up success opcodes

The seven-bit hash tag selects possible keys among eight control bytes. The lookup compares the selected slot's full byte before returning true.

- `Directory.starts_first_probe` handles every nonzero directory length. `GroupMatch.arrives_with_mask` computes the candidate bits from the linked group.
- `ProbeKey.checks_candidate` executes the trailing-zero lookup, the indirect call to byte equality, and the hit or retry. `ProbeMiss.retries_group` checks the masked increment when a group has no vacancy.
- `FirstProbe.first_group_miss` follows a vacant first group with no matching tag from the hash return through RET. `FirstProbe.first_group_hit` follows the first matching lane through RET when its key matches. `ProbeSequence.visits_once` establishes the search order for a 16-group table.

The scanner must classify every opcode even when unequal keys have the same tag. The spend proof also needs the relationship between insertion, the live table, and the BIP342 success set. [Script proof map](../../../../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan)

The linked insertion prologue reaches `runtime.memhash8` on a nonnil idle map, including when the map has zero entries. It passes the key pointer and live seed after four exact frame writes. The hasher, thunk and fallback return to `runtime.mapassign +96` with the byte hash computed from the entry byte, seed and process keys. From +96, another theorem saves that hash, sets the writing byte, follows a nonnil one-entry directory and loads its table at +282. For an all-empty selected group, a third theorem computes a zero candidate mask and reaches vacancy search at +604 with eight exact stack writes. From that state, a fourth local theorem uses the linked de Bruijn table to select vacant lane zero and observes 112 available growth slots at +820 without changing memory. A fifth theorem forms the lane-zero destination and reaches the linked `typedmemmove` entry with the key type, destination and original key pointer. It stops before the copy executes. These local theorems retain explicit heap layout and separation premises and are not yet composed into an assignment-entry-to-copy theorem. The insertion writes, table growth and loop preservation remain open. [Hasher return](SuccessAssignHashReturn.lean) · [Table selection](SuccessAssignTableEntry.lean) · [Empty-group probe](SuccessAssignEmptyGroup.lean) · [Vacancy selection](SuccessAssignVacancy.lean) · [Copy call](SuccessAssignSlot.lean) · [Initializer call](SuccessMapInit.lean)

`SuccessScan.AssignFirstCopyCall.reaches_first_key_copy` composes the +604
vacancy selection and +820 destination formation into a single linked path to
`typedmemmove`. It retains the caller's key pointer, type fields, and exact
two stack writes. The authenticated `internal/runtime/maps.typedmemmove`
wrapper then checks the live stack guard, creates its 32-byte frame and calls
`runtime.typedmemmove` with all three arguments intact. On the disabled
write-barrier path with distinct pointers, a further theorem reads the key
type's one-byte size and reaches `runtime.memmove` with destination, source,
size and exact 40-byte frame. The authenticated 816-byte `runtime.memmove`
body now has one-byte entry-to-RET proofs for both address orders. On the
first guest insertion, destination is below source, so the forward theorem
applies: it writes the source byte once, increments both pointers and returns
with zero remaining length. A guest checkpoint verifies that order, store
and register state. A composed theorem now follows that forward copy through
`runtime.typedmemmove` RET, restoring the wrapper's return PC and stack. The
earlier assignment prefix, wrapper and `mapassign` returns, and the map
invariant still need to be connected. [Composed copy call](SuccessAssignFirstCopyCall.lean) · [Typed-copy wrapper](SuccessTypedCopy.lean) · [Runtime copy prefix](SuccessRuntimeTypedCopyPrefix.lean) · [Typed-copy return](SuccessTypedCopyReturn.lean)
