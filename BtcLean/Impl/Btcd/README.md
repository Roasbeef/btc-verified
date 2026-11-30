# btcd consensus rules

`finality_eq_isLockTimeSatisfied` connects the machine words that btcd reads
to the existing Boolean Bitcoin rule. The transaction supplies its unsigned
32-bit lock time and input sequences in wire order. The signed Go height and
Unix seconds must equal the Lean context's height and selected time.
[Refinement theorem](Refinement.lean) · [Consensus rule](../../Consensus/TxContextual.lean)

Checked claims:

- `finality_eq_isLockTimeSatisfied` proves equality for both clock choices and
  all transaction bodies satisfying those two representation equalities.
- `scanSequences_result` and `scanSequences_bounded` prove that the scan accepts
  precisely when every input sequence is final and reads at most the input count.
- `rangeIndex_progress` and `rangeIndex_wellFounded` prove that the modeled
  Go range counter advances without signed overflow and cannot take infinitely
  many backedges at any fixed slice length. [Word-level contract](Finality.lean)

Why it matters: a block at exactly the transaction’s lock height can change
verdict on a single sequence field. The proof connects that boundary to
the code Goose translated from the btcd release. The caller supplies the
clock selection. [Go proof, assumptions and replay](../../../Verification/Btcd/README.md)


## Linux/riscv64 executable

The pinned Linux/riscv64 symbol implements the same rule on the initial
registers and byte-addressed memory of a represented Go call.

Checked claims:

- `executesFinality` proves finite execution to the caller’s return PC with
  the shared word-level verdict in x10 and the exact memory frame.
- `returns_isLockTimeSatisfied` identifies that result with the Boolean
  Bitcoin rule for the supplied clock and transaction body. [Binary theorems](RiscV/Proof.lean)

Why it matters: the result now covers optimized code from a reproducible
btcd executable, including inlining, compressed instruction lengths, calling
convention and the compiler’s stack spill. [Rebuild and trust boundary](../../../Verification/Btcd/RiscV/README.md)

The same ELF contains the Script handler for an executed code separator.
`CodeSeparator.returns_executed` identifies its two position stores, nil
error return and preserved registers. A later signature check consumes these
positions. [Handler theorem](RiscV/CodeSeparator.lean) · [Script VM milestones](../../../Verification/Btcd/ScriptVM/README.md)

The linked tokenizer returns false on an existing error or exhausted cursor.
On a live attempt with sufficient stack and the initialized table mapped,
it increments the opcode ordinal, reads the script byte and selects that
opcode’s width branch. For one-byte tokens the proof follows the call through
RET when the barrier is disabled or has room for a reservation.
[One-byte returns](RiscV/TokenizerBarrier.lean) · [Entry and stopping](RiscV/Tokenizer.lean) · [Width lookup](RiscV/TokenizerLookup.lean)
