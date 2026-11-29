import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets
import BtcVerified.Impl.Btcd.RiscV.SuccessProbeData
import Std.Tactic.BVDecide

/-!
  # When the linked Go map lookup exhausts a group

  With no key candidates left, the lookup tests the eight control bytes for an
  empty slot. Go encodes empty as 0x80 and deleted as 0xfe. Only an empty slot
  ends the probe in a well-formed table.

  Checked claims:
  * An empty lane sets the stop mask. A group of occupied and deleted lanes clears it.
  * A nonzero stop mask returns the zero-value address and a false membership flag.
  * A zero stop mask advances the probe sequence by its next increment.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeMiss

set_option maxRecDepth 8192

/-- Each lane contributes its high bit when bit seven is set and bit one is clear. -/
def emptyMask (control : Word) : Word :=
  (control &&& ~~~(control <<< 6)) &&& ProbeData.highBits

/-- A vacant lane makes the lookup's empty-slot mask nonzero. -/
theorem vacant_lane (control : Word) (i : Fin 8)
    (vacant : control.extractLsb' (8 * i.val) 8 = 0x80) : emptyMask control ≠ 0 := by
  obtain ⟨i, hi⟩ := i
  dsimp only at vacant
  interval_cases i <;>
    simp only [emptyMask, ProbeData.highBits, BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 6 = 64 by decide] <;> bv_decide

/-- A high bit in the stop mask identifies an empty lane whenever all eight
control bytes are occupied tags, deleted markers or empty markers. -/
theorem vacant_iff (control : Word) (i : Fin 8)
    (valid : let c := control.extractLsb' (8 * i.val) 8
             c < 128 ∨ c = 0xfe ∨ c = 0x80) :
    (emptyMask control).getLsbD (8 * i.val + 7) = true ↔
      control.extractLsb' (8 * i.val) 8 = 0x80 := by
  obtain ⟨i, hi⟩ := i
  dsimp only at valid ⊢
  interval_cases i <;>
    simp only [emptyMask, ProbeData.highBits, BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 6 = 64 by decide] <;> bv_decide

private theorem checkGroup (r : Nat → Word) (m : Memory) (control : Word)
    (code : Text.Mapped MapLookup.entry MapLookup.image m) (done : r 12 = 0)
    (high : r 14 = ProbeData.highBits) (ctrl : readLE m (readLE m (r 2 + 96) 8) 8 = control) :
    Arrives ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = MapLookup.entry + 568 ∧
      s.regs 12 = emptyMask control ∧ s.mem = m ∧
      ∀ j, j ≠ 12 → j ≠ 15 → j ≠ 31 → s.regs j = r j) := by
  symbol_step (MapLookup.entry, MapLookup.image, code) 428 4 (.beq 12 0 120)
  rw [ite_eq_left (beq_iff_eq.mpr done)]
  symbol_step (MapLookup.entry, MapLookup.image, code) 548 2 (.load 12 2 8 96)
  symbol_step (MapLookup.entry, MapLookup.image, code) 550 2 (.load 12 12 8 0)
  erw [ctrl]
  symbol_step (MapLookup.entry, MapLookup.image, code) 552 4 (.slli 15 12 6)
  symbol_step (MapLookup.entry, MapLookup.image, code) 556 4 (.xori 31 15 (-1))
  symbol_step (MapLookup.entry, MapLookup.image, code) 560 4 (.band 12 12 31)
  symbol_step (MapLookup.entry, MapLookup.image, code) 564 2 (.addi 0 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 566 2 (.band 12 12 14)
  refine ⟨_, .refl, rfl, ?_, rfl, ?_⟩
  · change (control &&& ((control <<< 6) ^^^ (-1))) &&& r 14 = _
    rw [high, show (-1 : Word) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
    rfl
  · intro j h12 h15 h31
    simp [put_apply, h12, h15, h31]

/-- With no remaining candidates and a vacant lane, the linked lookup retires
its return with Go's zero-value address and false. It restores the saved caller
link and stack, preserves the goroutine and performs no writes. -/
theorem returns_miss (r : Nat → Word) (m : Memory) (control : Word)
    (code : Text.Mapped MapLookup.entry MapLookup.image m) (done : r 12 = 0)
    (high : r 14 = ProbeData.highBits) (ctrl : readLE m (readLE m (r 2 + 96) 8) 8 = control)
    (vacant : emptyMask control ≠ 0) (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    Finishes ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = readLE m (r 2) 8 ∧
      s.regs 1 = readLE m (r 2) 8 ∧ s.regs 2 = r 2 + 104 ∧ s.regs 10 = ProbeData.zeroVal ∧
      s.regs 11 = 0 ∧ s.regs 27 = r 27 ∧ s.mem = m) := by
  obtain ⟨⟨pc, regs, mem⟩, path, hpc, mask, hm, frame⟩ := checkGroup r m control code done high ctrl
  dsimp only at hpc mask hm frame
  subst pc mem
  apply Finishes.prepend path
  symbol_step (MapLookup.entry, MapLookup.image, code) 568 4 (.beq 12 0 (-272))
  rw [mask, ite_eq_right (fun h => vacant (eq_of_beq h))]
  symbol_step (MapLookup.entry, MapLookup.image, code) 572 4 (.jal 0 44)
  symbol_step (MapLookup.entry, MapLookup.image, code) 616 4 (.auipc 10 0xb01000)
  symbol_step (MapLookup.entry, MapLookup.image, code) 620 4 (.addi 10 10 (-0x458))
  symbol_step (MapLookup.entry, MapLookup.image, code) 624 2 (.addi 11 0 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 626 2 (.load 1 2 8 0)
  symbol_step (MapLookup.entry, MapLookup.image, code) 628 4 (.addi 2 2 104)
  apply retireReturn (Text.decodedStep (entry := MapLookup.entry) (image := MapLookup.image)
    (by decide)
    632 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ code)
    ((Text.readText (by decide) code 632 4 (by decide)).trans (by decide))
  have sp := frame 2 (by decide) (by decide) (by decide)
  have g := frame 27 (by decide) (by decide) (by decide)
  refine ⟨?_, congrArg (fun p => readLE m p 8) sp,
    congrArg (· + 104) sp, rfl, rfl, g, rfl⟩
  simpa [execute, reg, put, sp] using aligned

/-- After exhausting a group with no vacant lane, the linked lookup reaches
the next group with its incremented probe count and masked group offset. -/
theorem retries_group (r : Nat → Word) (m : Memory) (control : Word)
    (code : Text.Mapped MapLookup.entry MapLookup.image m) (done : r 12 = 0)
    (high : r 14 = ProbeData.highBits) (ctrl : readLE m (readLE m (r 2 + 96) 8) 8 = control)
    (full : emptyMask control = 0) :
    Arrives ⟨MapLookup.entry + 428, r, m⟩ (fun s => s.pc = MapLookup.entry + 308 ∧
      s.regs 7 = r 6 &&& (r 11 + r 7 + 1) ∧ s.regs 11 = r 11 + 1 ∧ s.mem = m ∧
      ∀ j, j ∉ [7, 11, 12, 15, 31] → s.regs j = r j) := by
  obtain ⟨⟨pc, regs, mem⟩, path, hpc, mask, hm, frame⟩ := checkGroup r m control code done high ctrl
  dsimp only at hpc mask hm frame
  subst pc mem
  apply Arrives.prepend path
  symbol_step (MapLookup.entry, MapLookup.image, code) 568 4 (.beq 12 0 (-272))
  rw [ite_eq_left (beq_iff_eq.mpr (mask.trans full))]
  symbol_step (MapLookup.entry, MapLookup.image, code) 296 4 (.add 12 11 7)
  symbol_step (MapLookup.entry, MapLookup.image, code) 300 2 (.addi 12 12 1)
  symbol_step (MapLookup.entry, MapLookup.image, code) 302 4 (.band 7 6 12)
  symbol_step (MapLookup.entry, MapLookup.image, code) 306 2 (.addi 11 11 1)
  refine ⟨_, .refl, rfl, ?_, ?_, rfl, ?_⟩
  · change regs 6 &&& (regs 11 + regs 7 + 1) = _
    simp (disch := decide) only [frame]
  · exact congrArg (· + 1) (frame 11 (by decide) (by decide) (by decide))
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp [put_apply, hj, frame j hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeMiss
