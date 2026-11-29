import BtcVerified.Transaction.Tx

/-!
  # The spend under verification

  What Bitcoin Core's `GenericTransactionSignatureChecker` holds
  (`src/script/interpreter.h`, v28.0): the spending transaction, the index of
  the input being verified, and the outputs every input spends, in input
  order (`PrecomputedTransactionData::m_spent_outputs`). The amount BIP143
  signs is the spent output's value at the input's index.

  Witness stacks are given in wire order, bottom element first, exactly as
  `Tx` stores them: the last element is the top of the stack, as in Core's
  `CScriptWitness::stack`.
-/

namespace BtcVerified.Script

/-- One input of a transaction, together with every output the transaction
spends. -/
structure SpendContext where
  /-- The outputs spent by the transaction's inputs, in input order. -/
  spentOutputs : List TxOut
  /-- The index of the input being verified. -/
  index : Nat
  /-- The spending transaction. -/
  tx : Tx

namespace SpendContext

/-- The input being verified, if the index names one. -/
def input (ctx : SpendContext) : Option TxIn := ctx.tx.body.inputs.val[ctx.index]?

/-- The amount the verified input spends (`amount` in Core's checker): the
value of its spent output, or 0 if there is none. -/
def amount (ctx : SpendContext) : UInt64 :=
  ((ctx.spentOutputs[ctx.index]?).map TxOut.value).getD 0

end SpendContext

/-- The witness of the input at an index, bottom element first: empty for a
transaction in legacy form and for an index naming no input. -/
def _root_.BtcVerified.Tx.inputWitness (tx : Tx) (index : Nat) : List (List UInt8) :=
  match tx with
  | .legacy .. | .empty .. => []
  | .segwit _ inputs _ _ _ =>
    ((inputs.val[index]?).map fun input => input.witness.val.map Subtype.val).getD []

end BtcVerified.Script
