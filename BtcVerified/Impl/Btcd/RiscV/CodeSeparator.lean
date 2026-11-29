import BtcVerified.Impl.Btcd.RiscV.CodeSeparatorImage
import BtcVerified.Impl.Btcd.RiscV.Heap
import BtcVerified.Script.CodeSeparator

/-!
  # The linked OP_CODESEPARATOR handler

  Go passes the opcode pointer, data slice and engine pointer in x10 through
  x14. A nil error returns two zero words in x10 and x11. The tokenizer has
  already advanced when dispatch invokes this handler.

  Checked claims:
  * The RV64 call retires RET with a nil error after recording the next byte
    offset and, for a non-nil Taproot context, the current opcode ordinal.
  * Memory equals the specified field stores and all other registers except
    the two scratch registers x5 and x6 retain their entry values.
-/

set_option maxRecDepth 8192

namespace BtcVerified.Impl.Btcd.RiscV.CodeSeparator

/-- Apply the abstract separator state to the two represented Go fields. -/
def writeResult (m : Memory) (vm tap : Word) (sep : Script.CodeSeparator) : Memory :=
  let saved := store64 m (vm + 160) (BitVec.ofNat 64 sep.byteAfter)
  match sep.tapPosition with
  | none => saved
  | some pos => storeLE 4 saved (tap + 24) (pos.toBitVec.signExtend 64)

private theorem fieldApart (vm : Word) (off n : Nat) (lo : 168 ≤ off) (hi : off + n ≤ 424) :
    Apart (vm + 160) (vm + BitVec.ofNat 64 off) n := by
  intro j hj
  have eq : vm + BitVec.ofNat 64 off + BitVec.ofNat 64 j - (vm + 160) =
      BitVec.ofNat 64 (off + j - 160) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    have sum : off + j - 160 + 160 = off + j := by omega
    calc
      vm + BitVec.ofNat 64 off + BitVec.ofNat 64 j = vm + BitVec.ofNat 64 (off+j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      _ = vm + BitVec.ofNat 64 (off+j-160+160) := by rw [sum]
      _ = _ := by
        rw [BitVec.ofNat_add]
        change vm + (BitVec.ofNat 64 (off+j-160) + 160) = BitVec.ofNat 64 (off+j-160) + (vm + 160)
        rw [← BitVec.add_assoc, BitVec.add_comm vm (BitVec.ofNat 64 _), BitVec.add_assoc]
  have bound : off + j - 160 < 2 ^ 64 := by omega
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  omega

local macro "op_step" off:num n:num op:term : tactic =>
  `(tactic|
    (apply advance (Text.decodedStep (entry := entry) (image := image) (by decide)
       $off $n $op (by decide) (by decide) (by decide) (by decide) _ _ (by assumption))
     simp (config := { decide := true }) only [execute, reg, put_apply, ↓reduceIte,
       State.pc, State.regs, State.mem]))

private theorem returnNil (r : Nat → Word) (m : Memory) (hm : Text.Mapped entry image m)
    (initial : Nat → Word) (postMem : Memory) (same : m = postMem)
    (kept : ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 10 → i ≠ 11 → r i = initial i)
    (ra : initial 1 &&& ~~~1 = initial 1) :
    Finishes ⟨entry + 24, r, m⟩ (fun t =>
      t.pc = initial 1 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = postMem ∧
      ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 10 → i ≠ 11 → t.regs i = initial i) := by
  op_step 24 2 (.addi 10 0 0)
  op_step 26 2 (.addi 11 0 0)
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    28 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ hm)
    ((Text.readText (by decide) hm 28 4 (by decide)).trans (by decide))
  have h1 := kept 1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, rfl, rfl, same, ?_⟩
  · change (r 1 + 0) &&& ~~~1 = initial 1
    rw [show r 1 + 0 = r 1 from BitVec.add_zero _, h1, ra]
  · intro i h5 h6 h10 h11
    simpa [execute, put_apply, put, h10, h11] using kept i h5 h6 h10 h11

/-- The represented call returns nil after writing exactly the abstract
executed-separator positions and preserving every other non-scratch register. -/
theorem returns_executed (r : Nat → Word) (m : Memory) (nextByte : Nat)
    (ordinal : UInt32) (tap : Word)
    (mapped : Text.Mapped entry image m)
    (byteRep : ((readLE m (r 14 + 196) 4).truncate 32).toInt = (nextByte : Int))
    (ctxRep : readLE m (r 14 + 416) 8 = tap)
    (opRep : tap ≠ 0 → (readLE m (r 14 + 200) 4).truncate 32 = ordinal.toBitVec)
    (codeVM : Apart (r 14 + 160) entry image.size)
    (codeTap : tap ≠ 0 → ∀ i, i < image.size →
      4 ≤ (entry + BitVec.ofNat 64 i - (tap + 24)).toNat)
    (ra : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = writeResult m (r 14) tap (Script.CodeSeparator.executed nextByte ordinal (tap != 0)) ∧
      ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 10 → i ≠ 11 → t.regs i = r i) := by
  let byte := BitVec.ofNat 64 nextByte
  have sx : ((readLE m (r 14 + 196) 4).truncate 32).signExtend 64 = byte := by
    rw [BitVec.signExtend, byteRep, BitVec.ofInt_natCast]
  have hm := mapped.afterStore 8 byte codeVM
  have hc := read_after_spill m (r 14 + 160) (r 14 + 416) byte 8
    (fieldApart (r 14) 416 8 (by decide) (by decide))
  have hp := read_after_spill m (r 14 + 160) (r 14 + 200) byte 4
    (fieldApart (r 14) 200 4 (by decide) (by decide))
  op_step 0 4 (.lw 5 14 196)
  rw [sx]
  op_step 4 4 (.sd 14 5 160)
  op_step 8 4 (.load 5 14 8 416)
  rw [hc, ctxRep]
  op_step 12 4 (.beq 5 0 12)
  by_cases null : tap = 0
  · rw [null]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply returnNil _ _ hm
    · rfl
    · intro i h5 h6 h10 h11
      simp [put_apply, h5]
    · exact ra
  · rw [ite_eq_right (fun h => null (beq_iff_eq.mp h))]
    op_step 16 4 (.lw 6 14 200)
    rw [hp, opRep null]
    op_step 20 4 (.sw 5 6 24)
    apply returnNil _ _ (hm.afterStore 4 _ (codeTap null))
    · have mode : (tap != 0) = true := bne_iff_ne.mpr null
      rw [mode]
      rfl
    · intro i h5 h6 h10 h11
      simp [put_apply, h5, h6]
    · exact ra

end BtcVerified.Impl.Btcd.RiscV.CodeSeparator
