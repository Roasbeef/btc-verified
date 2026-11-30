/-!
  # The committed bit

  The payload a BitVM bit commitment commits to: a single bit.
-/

namespace BtcLean.BitVM.BitCommitment

/-- The committed payload is a bit. -/
inductive Bit where
  | zero
  | one
  deriving DecidableEq, Repr

end BtcLean.BitVM.BitCommitment
