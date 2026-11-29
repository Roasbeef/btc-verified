import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets
import BtcVerified.Impl.Btcd.RiscV.SuccessProbeData
import Std.Tactic.BVDecide

/-!
  # Candidate control bytes in the linked Go map lookup

  After selecting a table and a group index, runtime.mapaccess2 loads the group's
  eight control bytes as one little-endian word. It broadcasts the seven-bit hash
  tag to all eight lanes and uses a word subtraction to find candidate slots.

  Checked claims:
  * The linked block from +308 to +428 loads the selected group and leaves the
    computed candidate mask in x12, spilling the probe index, offset and group pointer.
  * The mask is zero exactly when no lane matches. Every matching lane sets its high bit.
    A borrow from a lower lane can also
    set the bit for a different control byte.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch

set_option maxRecDepth 8192

/-- The candidate mask marks high bits after subtracting the repeated one-byte
constant from the control word XORed with the broadcast tag. -/
def candidateMask (control : Word) (tag : BitVec 7) : Word :=
  let diff := control ^^^ (0x0101010101010101 * tag.zeroExtend 64)
  (~~~diff &&& (diff - 0x0101010101010101)) &&& 0x8080808080808080

/-- Each control byte equal to the tag sets the high bit in its mask lane. -/
theorem matching_lane_set (control : Word) (tag : BitVec 7) (i : Fin 8)
    (eq : control.extractLsb' (8 * i.val) 8 = tag.zeroExtend 8) :
    (candidateMask control tag).getLsbD (8 * i.val + 7) = true := by
  obtain ⟨i, bound⟩ := i
  dsimp only at eq ⊢
  interval_cases i <;> simp only [candidateMask, BitVec.sub_eq_add_neg] <;> bv_decide

/-- The candidate loop sees a zero mask exactly when all eight control bytes differ
from the tag, even though individual nonzero lanes can include false positives. -/
theorem mask_eq_zero_iff (control : Word) (tag : BitVec 7) :
    candidateMask control tag = 0 ↔
      ∀ i : Fin 8, control.extractLsb' (8 * i.val) 8 ≠ tag.zeroExtend 8 := by
  constructor
  · intro zero i eq
    simpa [zero] using matching_lane_set control tag i eq
  · intro none
    have lanes : ∀ i ∈ List.range 8,
        control.extractLsb' (8 * i) 8 ≠ tag.zeroExtend 8 := fun i hi =>
      none ⟨i, List.mem_range.mp hi⟩
    simp [List.range_succ] at lanes
    simp only [candidateMask, BitVec.sub_eq_add_neg]
    bv_decide

/-- A marked lane contains either the requested tag or the tag differing only
in bit zero. In particular, an empty or deleted control byte can never match. -/
theorem candidate_lane_tag (control : Word) (tag : BitVec 7) (i : Fin 8)
    (marked : (candidateMask control tag).getLsbD (8 * i.val + 7) = true) :
    let byte := control.extractLsb' (8 * i.val) 8
    byte = tag.zeroExtend 8 ∨ byte = tag.zeroExtend 8 ^^^ 1 := by
  obtain ⟨i, hi⟩ := i
  dsimp only at marked ⊢
  interval_cases i <;> simp only [candidateMask, BitVec.sub_eq_add_neg] at marked <;> bv_decide

/-- Marked slots have occupied control bytes, including when a subtraction
borrow marks an extra slot. The lookup never compares an unused slot's key. -/
theorem candidate_lane_occupied (control : Word) (tag : BitVec 7) (i : Fin 8)
    (marked : (candidateMask control tag).getLsbD (8 * i.val + 7) = true) :
    control.extractLsb' (8 * i.val) 8 < 128 := by
  rcases candidate_lane_tag control tag i marked with exactTag | neighbor
  · rw [exactTag]
    bv_decide
  · rw [neighbor]
    bv_decide

/-- In the group beginning with control bytes 2 and 3, a search for tag 2 sets
both low lanes' high bits, including the one for control byte 3. -/
theorem borrow_marks_unequal_lane :
    candidateMask 0x8080808080800302 2 = 0x8080 ∧
    ((0x8080808080800302 : Word) >>> 8).truncate 8 ≠ (2 : BitVec 8) := by decide

/-- The selected group's address uses the group stride in the linked map type. -/
def groupAddress (groups offset : Word) : Word := offset * ProbeData.groupSize + groups

private def saveProbe (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 m (r 2 + 48) (r 11)) (r 2 + 56) (r 7)

/-- The probe saves its sequence index, group offset and selected group pointer. -/
def probeMemory (r : Nat → Word) (m : Memory) (group : Word) : Memory :=
  store64 (saveProbe r m) (r 2 + 96) group

private theorem saved_read (r : Nat → Word) (m : Memory) (a : Word)
    (safe : DisjointRead (r 2) 104 a 8) : readLE (saveProbe r m) a 8 = readLE m a 8 :=
  ((safe.storeField 56 8 (by decide)).read_store _ _).trans
    ((safe.storeField 48 8 (by decide)).read_store _ _)

/-- The probe leaves every read outside the 104-byte runtime frame unchanged. -/
theorem probeMemory_read (r : Nat → Word) (m : Memory) (group a : Word) (n : Nat)
    (safe : DisjointRead (r 2) 104 a n) : readLE (probeMemory r m group) a n = readLE m a n :=
  ((safe.storeField 96 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 56 8 (by decide)).read_store _ _).trans
      ((safe.storeField 48 8 (by decide)).read_store _ _)

/-- The probe frame holds the sequence index at offset 48, the group offset at 56,
and the selected group pointer at 96. -/
theorem probeMemory_spills (r : Nat → Word) (m : Memory) (group : Word) :
    let out := probeMemory r m group
    readLE out (r 2 + 48) 8 = r 11 ∧ readLE out (r 2 + 56) 8 = r 7 ∧
      readLE out (r 2 + 96) 8 = group := by
  exact ⟨(DisjointRead.read_field _ (r 2) 96 48 _ 8 8 (by decide)).trans
      ((DisjointRead.read_field _ (r 2) 56 48 _ 8 8 (by decide)).trans (readLE_store64 ..)),
    (DisjointRead.read_field _ (r 2) 96 56 _ 8 8 (by decide)).trans (readLE_store64 ..),
    readLE_store64 ..⟩

private theorem machineMask (control : Word) (tag : BitVec 7) :
    let diff := control ^^^ (ProbeData.ones * tag.zeroExtend 64)
    ((diff ^^^ (-1 : Word)) &&& (diff + ProbeData.negOnes)) &&& ProbeData.highBits =
      candidateMask control tag := by
  dsimp only
  rw [show (-1 : Word) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
  simp [candidateMask, ProbeData.ones, ProbeData.highBits, ProbeData.negOnes, BitVec.sub_eq_add_neg]

private theorem finishMask (r : Nat → Word) (m : Memory) (control : Word) (tag : BitVec 7)
    (code : Text.Mapped MapLookup.entry MapLookup.image m) (ctrl : r 12 = control)
    (broadcast : r 14 = ProbeData.ones * tag.zeroExtend 64)
    (negOnes : readLE m ProbeData.negOnesAddr 8 = ProbeData.negOnes)
    (high : readLE m ProbeData.highBitsAddr 8 = ProbeData.highBits)
    (post : State → Prop)
    (done : ∀ s : State, s.pc = MapLookup.entry + 428 → s.regs 12 = candidateMask control tag →
      s.regs 13 = r 13 → s.regs 14 = ProbeData.highBits → s.regs 16 = ProbeData.negOnes →
      s.mem = m → (∀ j, j < 12 ∨ 16 < j → s.regs j = r j) → post s) :
    Arrives ⟨MapLookup.entry + 340, r, m⟩ post := by
  symbol_step (MapLookup.entry, MapLookup.image, code) 340 4 (.bxor 15 12 14)
  rw [ctrl, broadcast]
  symbol_step (MapLookup.entry, MapLookup.image, code) 344 4 (.auipc 16 0x648000)
  symbol_step (MapLookup.entry, MapLookup.image, code) 348 4 (.load 16 16 8 (-0x630))
  erw [show readLE m (MapLookup.entry + 344#64 + 0x648000 + (-0x630)) 8 = _ from negOnes]
  symbol_step (MapLookup.entry, MapLookup.image, code) 352 2 (.add 15 15 16)
  symbol_step (MapLookup.entry, MapLookup.image, code) 354 2 (.bxor 12 12 14)
  rw [ctrl, broadcast]
  symbol_step (MapLookup.entry, MapLookup.image, code) 356 4 (.xori 12 12 (-1))
  symbol_step (MapLookup.entry, MapLookup.image, code) 360 2 (.band 12 12 15)
  symbol_step (MapLookup.entry, MapLookup.image, code) 362 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 364 4 (.auipc 14 0x647000)
  symbol_step (MapLookup.entry, MapLookup.image, code) 368 4 (.load 14 14 8 0x1a4)
  erw [show readLE m (MapLookup.entry + 364#64 + 0x647000 + 0x1a4) 8 = _ from high]
  symbol_step (MapLookup.entry, MapLookup.image, code) 372 2 (.band 12 12 14)
  symbol_step (MapLookup.entry, MapLookup.image, code) 374 4 (.jal 0 54)
  refine ⟨_, .refl, done _ rfl ?_ rfl rfl rfl rfl ?_⟩
  · exact machineMask control tag
  · intro j hj
    have h12 : j ≠ 12 := by omega
    have h14 : j ≠ 14 := by omega
    have h15 : j ≠ 15 := by omega
    have h16 : j ≠ 16 := by omega
    simp [put_apply, h12, h14, h15, h16]

/-- The linked probe reads the selected group's control word and reaches the
candidate loop at +428 with the computed mask in x12. Its only three writes
save the live probe state in the frame, and registers outside x12–x16 are preserved. -/
theorem arrives_with_mask (r : Nat → Word) (m : Memory) (groups control : Word) (tag : BitVec 7)
    (code : Text.Mapped MapLookup.entry MapLookup.image m) (typeReg : r 9 = mapType)
    (tagReg : r 8 = tag.zeroExtend 64)
    (stride : readLE m (mapType + 80) 8 = ProbeData.groupSize)
    (dataPtr : readLE m (r 5 + 16) 8 = groups)
    (ctrl : readLE m (groupAddress groups (r 7)) 8 = control)
    (ones : readLE m ProbeData.onesAddr 8 = ProbeData.ones)
    (negOnes : readLE m ProbeData.negOnesAddr 8 = ProbeData.negOnes)
    (high : readLE m ProbeData.highBitsAddr 8 = ProbeData.highBits)
    (codeSafe : DisjointRead (r 2) 104 MapLookup.entry MapLookup.image.size)
    (safe : ∀ a ∈ [mapType + 80, r 5 + 16, groupAddress groups (r 7), ProbeData.onesAddr,
      ProbeData.negOnesAddr, ProbeData.highBitsAddr], DisjointRead (r 2) 104 a 8) :
    Arrives ⟨MapLookup.entry + 308, r, m⟩ (fun s => s.pc = MapLookup.entry + 428 ∧
      s.regs 12 = candidateMask control tag ∧ s.regs 13 = ProbeData.ones ∧
      s.regs 14 = ProbeData.highBits ∧ s.regs 16 = ProbeData.negOnes ∧
      readLE s.mem (r 2 + 96) 8 = groupAddress groups (r 7) ∧
      s.mem = probeMemory r m (groupAddress groups (r 7)) ∧
      ∀ j, j < 12 ∨ 16 < j → s.regs j = r j) := by
  let group := groupAddress groups (r 7)
  have first := code.afterStore 8 (r 11) (codeSafe.storeField 48 8 (by decide))
  have second := first.afterStore 8 (r 7) (codeSafe.storeField 56 8 (by decide))
  have all := second.afterStore 8 group (codeSafe.storeField 96 8 (by decide))
  have saved (a) (ha : DisjointRead (r 2) 104 a 8) := saved_read r m a ha
  have finalRead (a) (ha : DisjointRead (r 2) 104 a 8) :
      readLE (probeMemory r m group) a 8 = readLE m a 8 :=
    probeMemory_read r m group a 8 ha
  simp only [probeMemory, saveProbe, store64] at saved finalRead
  symbol_step (MapLookup.entry, MapLookup.image, code) 308 2 (.sd 2 11 48)
  symbol_step (MapLookup.entry, MapLookup.image, first) 310 2 (.sd 2 7 56)
  symbol_step (MapLookup.entry, MapLookup.image, second) 312 2 (.load 12 9 8 80)
  erw [typeReg, show readLE _ (mapType + 80#64) 8 = _ from
    (saved _ (safe _ (by simp))).trans stride]
  symbol_step (MapLookup.entry, MapLookup.image, second) 314 4 (.mul 12 7 12)
  symbol_step (MapLookup.entry, MapLookup.image, second) 318 4 (.load 13 5 8 16)
  erw [show readLE _ (r 5 + 16#64) 8 = _ from (saved _ (safe _ (by simp))).trans dataPtr]
  symbol_step (MapLookup.entry, MapLookup.image, second) 322 2 (.add 12 12 13)
  symbol_step (MapLookup.entry, MapLookup.image, second) 324 4 (.auipc 13 0x648000)
  symbol_step (MapLookup.entry, MapLookup.image, second) 328 4 (.load 13 13 8 (-0x6ac))
  erw [show MapLookup.entry + 324#64 + 0x648000 + (-0x6ac) = ProbeData.onesAddr by decide,
    show readLE _ ProbeData.onesAddr 8 = _ from (saved _ (safe _ (by simp))).trans ones]
  symbol_step (MapLookup.entry, MapLookup.image, second) 332 4 (.mul 14 13 8)
  erw [tagReg]
  symbol_step (MapLookup.entry, MapLookup.image, second) 336 2 (.sd 2 12 96)
  symbol_step (MapLookup.entry, MapLookup.image, all) 338 2 (.load 12 12 8 0)
  erw [show readLE _ (r 7 * ProbeData.groupSize + groups) 8 = _ from
    (finalRead _ (safe (groupAddress groups (r 7)) (by simp))).trans ctrl]
  apply finishMask _ _ control tag all rfl rfl
      ((finalRead _ (safe _ (by simp))).trans negOnes)
      ((finalRead _ (safe _ (by simp))).trans high)
  intro s pc mask onesReg highReg negReg mem rest
  refine ⟨pc, mask, onesReg, highReg, negReg, ?_, mem, ?_⟩
  · rw [mem]
    exact readLE_store64 ..
  · intro j hj
    rw [rest j hj]
    have h12 : j ≠ 12 := by omega
    have h13 : j ≠ 13 := by omega
    have h14 : j ≠ 14 := by omega
    simp [put_apply, h12, h13, h14]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch
