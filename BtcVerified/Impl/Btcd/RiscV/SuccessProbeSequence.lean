import BtcVerified.Impl.Btcd.RiscV.SuccessProbeMiss

/-!
  # Probe termination for a 128-slot table

  A table with sixteen groups uses four bits of group index. After searching
  a group the linked code adds the next probe increment and masks the result.

  Checked claims:
  * The linked masked update agrees with four-bit addition.
  * From any first group, the first sixteen visits cover every group once.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeSequence

/-- Group visited after the given number of unsuccessful sixteen-group probes. -/
def groupAt (start : BitVec 4) : Nat → BitVec 4
  | 0 => start
  | n + 1 => groupAt start n + BitVec.ofNat 4 (n + 1)

/-- Masking the linked next-group expression by fifteen gives the zero-extended
sum of the low four bits, including wraparound. -/
theorem masked_update (offset count : Word) :
    15 &&& (count + offset + 1) =
      ((offset.truncate 4 + count.truncate 4 + 1).zeroExtend 64) := by bv_decide

/-- When a group in a 128-slot table has no candidate or vacancy, the linked
lookup advances to precisely the next index in the sixteen-group traversal.
The mask, memory, stack and goroutine survive this step. -/
theorem retry_visits_next (r : Nat → Word) (m : Memory) (control : Word)
    (start : BitVec 4) (n : Nat) (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (done : r 12 = 0) (high : r 14 = ProbeData.highBits)
    (ctrl : readLE m (readLE m (r 2 + 96) 8) 8 = control) (full : ProbeMiss.emptyMask control = 0)
    (size : r 6 = 15) (offset : r 7 = (groupAt start n).zeroExtend 64)
    (count : r 11 = BitVec.ofNat 64 n) :
    Arrives ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = MapLookup.entry + 308 ∧
      s.regs 7 = (groupAt start (n + 1)).zeroExtend 64 ∧ s.regs 11 = BitVec.ofNat 64 (n + 1) ∧
      s.regs 6 = 15 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.mem = m) := by
  obtain ⟨s, path, pc, group, index, mem, frame⟩ := ProbeMiss.retries_group r m control
    code done high ctrl full
  refine ⟨s, path, pc, ?_, ?_, (frame 6 (by decide)).trans size, frame 2 (by decide),
    frame 27 (by decide), mem⟩
  · rw [group, size, masked_update, count, offset, groupAt]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  · rw [index, count, BitVec.ofNat_add]
    rfl

private theorem groupAt_add (start : BitVec 4) (n : Nat) :
    groupAt start n = start + groupAt 0 n := by
  induction n with
  | zero => exact (BitVec.add_zero _).symm
  | succ n ih => simp only [groupAt, ih, BitVec.add_assoc]

/-- From any start, every group appears at exactly one index below sixteen. -/
theorem visits_once (start target : BitVec 4) : ∃! i : Fin 16, groupAt start i.val = target := by
  have permutation : ∀ t : Fin 16, ∃ i : Fin 16,
      groupAt 0 i.val = BitVec.ofFin t ∧ ∀ j : Fin 16, groupAt 0 j.val = BitVec.ofFin t → j = i :=
    by decide
  obtain ⟨i, hi, unique⟩ := permutation (target - start).toFin
  change groupAt 0 i.val = target - start at hi
  refine ⟨i, ?_, ?_⟩
  · change groupAt start i.val = target
    rw [groupAt_add, hi, BitVec.add_comm, BitVec.sub_add_cancel]
  · intro j hj
    apply unique
    change groupAt 0 j.val = target - start
    rw [groupAt_add] at hj
    rw [← hj, BitVec.add_comm, BitVec.add_sub_cancel]

/-- A vacancy somewhere in the table occurs within the first sixteen visits. -/
theorem reaches_vacancy (start : BitVec 4) (vacant : BitVec 4 → Prop)
    (space : ∃ g, vacant g) : ∃ i : Fin 16, vacant (groupAt start i.val) := by
  obtain ⟨target, h⟩ := space
  obtain ⟨i, visit, _⟩ := visits_once start target
  exact ⟨i, visit ▸ h⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeSequence
