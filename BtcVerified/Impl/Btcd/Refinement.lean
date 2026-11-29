import BtcVerified.Consensus.TxContextual
import BtcVerified.Impl.Btcd.Finality

/-!
  # The btcd finality contract decides absolute lock time

  The arguments to the Go helper use signed 32-bit heights and signed 64-bit
  Unix seconds. Their signed values must represent the context supplied to the
  Bitcoin rule. The context explicitly selects the clock.

  Checked claims:
  * The Go contract and the existing absolute lock-time checker return the
    same Boolean on every represented context and transaction body.
-/

namespace BtcVerified.Impl.Btcd

/-- When the signed Go height and cutoff represent the selected Lean context,
the btcd finality contract returns the absolute lock-time checker's verdict. -/
theorem finality_eq_isLockTimeSatisfied (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (height : BitVec 32) (unix : BitVec 64)
    (heightRep : height.toInt = (ctx.height : Int))
    (timeRep : unix.toInt = (ctx.timeFor clock : Int)) :
    finality body.lockTime.toBitVec height unix (body.inputs.val.map (·.sequence.toBitVec)) =
      body.isLockTimeSatisfied clock ctx := by
  have lockBound := body.lockTime.toBitVec.isLt
  have hmin := BitVec.le_toInt (x := height)
  have hmax := BitVec.toInt_lt (x := height)
  have widenLock : (BitVec.ofInt 64 body.lockTime.toBitVec.toNat).toInt =
      (body.lockTime.toNat : Int) := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  have widenHeight : (BitVec.ofInt 64 height.toInt).toInt = height.toInt := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [TxBody.isLockTimeSatisfied_iff, TxBody.lockTimeSatisfied_iff_core]
  have seqs : (body.inputs.val.map (·.sequence.toBitVec)).all (· == 0xffffffff) = true ↔
      ∀ input ∈ body.inputs.val, input.sequence = Consensus.sequenceFinal := by
    simp [Consensus.sequenceFinal, ← UInt32.toBitVec_inj]
  by_cases zero : body.lockTime = 0
  · simp [finality, zero]
  have nonzero : body.lockTime.toBitVec ≠ 0 := fun h => zero (UInt32.toBitVec_inj.mp h)
  unfold finality
  rw [ite_eq_right nonzero, widenLock, scanSequences_result]
  simp only [zero, false_or]
  let limit := if body.lockTime.toNat < Consensus.lockTimeThreshold then ctx.height
    else ctx.timeFor clock
  have cutoff : (if (body.lockTime.toBitVec.toNat : Int) < 500000000
      then BitVec.ofInt 64 height.toInt else unix).toInt = (limit : Int) := by
    unfold limit
    by_cases low : body.lockTime.toNat < Consensus.lockTimeThreshold
    · have small : (body.lockTime.toBitVec.toNat : Int) < 500000000 := by
        change body.lockTime.toBitVec.toNat < 500000000 at low
        omega
      rw [ite_eq_left small, ite_eq_left low, widenHeight, heightRep]
    · have large : ¬ (body.lockTime.toBitVec.toNat : Int) < 500000000 := by
        change ¬ body.lockTime.toBitVec.toNat < 500000000 at low
        omega
      rw [ite_eq_right large, ite_eq_right low, timeRep]
  rw [cutoff]
  change (if (body.lockTime.toNat : Int) < (limit : Int) then true else _) = true ↔
    body.lockTime.toNat < limit ∨ _
  by_cases past : body.lockTime.toNat < limit
  · simp [past, Int.ofNat_lt.mpr past]
  · simpa only [past, false_or, ite_eq_right (mt Int.ofNat_lt.mp past)] using seqs

end BtcVerified.Impl.Btcd
