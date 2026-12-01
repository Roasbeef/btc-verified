import BtcLean.Script.Spend.SpendError

/-!
  # Why an extended spend failed

  Every consensus failure keeps its `SpendError` (`spend`); the proposed
  opcodes add their own reasons.
-/

namespace BtcLean.Script.Ext

/-- The reason an extended script or spend failed. -/
inductive ExtError where
  /-- A failure the consensus rule also reports. -/
  | spend (error : SpendError)
  /-- `OP_CHECKCONTRACTVERIFY`: an `<index>`, `<pk>` or `<taptree>` operand
  outside the values BIP 443 allows. -/
  | ccvOperand
  /-- `OP_CHECKCONTRACTVERIFY`: the index names no input or output. -/
  | ccvIndex
  /-- `OP_CHECKCONTRACTVERIFY`: a tweak failed (a key that does not lift, a
  tweak not below the group order, or the point at infinity). -/
  | ccvKey
  /-- `OP_CHECKCONTRACTVERIFY`: the checked scriptPubKey is not the P2TR
  script of the computed key. -/
  | ccvMismatch
  /-- `OP_CHECKCONTRACTVERIFY` deduct mode: the residual is below the
  output amount. -/
  | ccvAmount
  /-- `OP_TX`: a negative selector, or a selector with only defined bits
  that this model does not implement. -/
  | txSelector
  /-- `OP_TX`: the selected output does not exist. -/
  | txIndex
  deriving DecidableEq, Repr

end BtcLean.Script.Ext
