import BtcLean.Script.Spend.SpendContext

/-!
  # What the proposed opcodes read from the spend

  The consensus interpreter's `SignatureChecker` answers only signature and
  lock-time questions. `OP_TX` and `OP_CHECKCONTRACTVERIFY` read more: the
  current input's index and amount, every spent output, every output, and
  the current input's Taproot internal key and script-tree Merkle root.
  The last two are known to `verifyTaproot` (from the control block) but are
  not passed down to the script; `xVerifyTaproot` passes them here.

  `TxView.ofSpend` builds the view from a `SpendContext`; the current
  input's amount is `SpendContext.amount`, the value of its spent output (or
  `0` if there is none).
-/

namespace BtcLean.Script.Ext

/-- The transaction data the proposed opcodes read, for one input. -/
structure TxView where
  /-- The index of the current input. -/
  index : Nat
  /-- The outputs spent by the transaction's inputs, in input order. -/
  spentOutputs : List TxOut
  /-- The transaction's outputs. -/
  outputs : List TxOut
  /-- The current input's 32-byte x-only Taproot internal key. -/
  internalKey : List UInt8
  /-- The current input's Taproot script-tree Merkle root. -/
  merkleRoot : List UInt8

namespace TxView

/-- The current input's amount: the value of its spent output, or `0`. -/
def amount (v : TxView) : UInt64 := ((v.spentOutputs[v.index]?).map TxOut.value).getD 0

/-- The view of a spend, given the input's internal key and Merkle root. -/
def ofSpend (ctx : SpendContext) (internalKey merkleRoot : List UInt8) : TxView :=
  ⟨ctx.index, ctx.spentOutputs, ctx.tx.body.outputs.val, internalKey, merkleRoot⟩

/-- The view of a spend has the spend's amount. -/
theorem ofSpend_amount (ctx : SpendContext) (internalKey merkleRoot : List UInt8) :
    (ofSpend ctx internalKey merkleRoot).amount = ctx.amount := rfl

end TxView

end BtcLean.Script.Ext
