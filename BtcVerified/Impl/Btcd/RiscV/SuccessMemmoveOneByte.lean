import BtcVerified.Impl.Btcd.RiscV.SuccessRuntimeTypedCopyPrefix
import BtcVerified.Impl.Btcd.RiscV.SuccessMemmoveImage
import Std.Tactic.BVDecide

/-!
  # Linked one-byte Go memory copy

  The first map key is copied by the linked `runtime.memmove` body. Its
  destination-below-source, one-byte path copies forwards. The converse
  address ordering takes a distinct backwards path. Both paths retire the
  linked return instruction. This leaf stops before the typed-copy caller
  resumes.

  Checked claims:
  * The linked byte copier reads one source byte and writes one destination
    byte, with no other memory effect.
  * It returns in finite steps with the original return address and stack.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.Memmove

set_option maxRecDepth 65536

/-- Memory after copying exactly one source byte to the destination. -/
def copyMemory (r : Nat → Word) (m : Memory) : Memory :=
  storeLE 1 m (r 10) ((m (r 11)).signExtend 64)

/-- Inputs for the backward one-byte copy path. -/
structure Input (r : Nat → Word) (m : Memory) : Prop where
  /-- The authenticated byte-copy symbol is mapped. -/
  code : Text.Mapped entry image m
  /-- The source address is below the destination address. -/
  backward : (r 11).toNat < (r 10).toNat
  /-- Exactly one byte is requested. -/
  oneByte : r 12 = 1
  /-- The destination byte does not overwrite fetched instructions. -/
  codeSafe : DisjointRead (r 10) 1 entry image.size
  /-- The caller's return PC is aligned as required by JALR. -/
  aligned : r 1 &&& ~~~1 = r 1

/-- On the backward one-byte path, the linked Go copier writes exactly the
source byte to the destination and retires RET with the caller's stack. -/
theorem copies_one_byte_and_returns (r : Nat → Word) (m : Memory) (v : Input r m) :
    Finishes ⟨entry, r, m⟩ (fun s =>
      s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = r 10 ∧ s.regs 11 = r 11 ∧ s.regs 12 = 0 ∧
      s.regs 14 = (m (r 11)).signExtend 64 ∧ s.mem = copyMemory r m) := by
  have codeOut : Text.Mapped entry image (copyMemory r m) :=
    v.code.afterStore 1 ((m (r 11)).signExtend 64) v.codeSafe
  symbol_step (entry, image, v.code) 0 4 (.beq 10 11 812)
  have distinct : r 10 ≠ r 11 := by
    intro equal
    have impossible := v.backward
    rw [equal] at impossible
    exact (Nat.lt_irrefl _ impossible)
  rw [ite_eq_right (fun equal => distinct (beq_iff_eq.mp equal))]
  symbol_step (entry, image, v.code) 4 4 (.beq 12 0 808)
  rw [v.oneByte]
  symbol_step (entry, image, v.code) 8 4 (.bltu 11 10 406)
  rw [ite_eq_left (decide_eq_true v.backward)]
  symbol_step (entry, image, v.code) 414 2 (.add 10 10 12)
  symbol_step (entry, image, v.code) 416 2 (.add 11 11 12)
  symbol_step (entry, image, v.code) 418 2 (.addi 9 0 8)
  symbol_step (entry, image, v.code) 420 4 (.blt 12 9 322)
  rw [v.oneByte]
  rw [ite_eq_left (by decide)]
  symbol_step (entry, image, v.code) 742 2 (.addi 9 0 4)
  symbol_step (entry, image, v.code) 744 4 (.blt 12 9 46)
  rw [v.oneByte]
  rw [ite_eq_left (by decide)]
  symbol_step (entry, image, v.code) 790 4 (.beq 12 0 22)
  rw [v.oneByte]
  rw [ite_eq_right (by decide)]
  symbol_step (entry, image, v.code) 794 2 (.addi 10 10 (-1))
  symbol_step (entry, image, v.code) 796 2 (.addi 11 11 (-1))
  symbol_step (entry, image, v.code) 798 4 (.lb 14 11 0)
  symbol_step (entry, image, v.code) 802 4 (.sb 10 14 0)
  have dst : r 10 + 1 + (-1) = r 10 := by bv_decide
  have src : r 11 + 1 + (-1) = r 11 := by bv_decide
  rw [dst, src]
  change Finishes { pc := entry + 806, regs := _, mem := copyMemory r m } _
  symbol_step (entry, image, codeOut) 806 2 (.addi 12 12 (-1))
  symbol_step (entry, image, codeOut) 808 4 (.jal 0 (-18))
  symbol_step (entry, image, codeOut) 790 4 (.beq 12 0 22)
  rw [v.oneByte]
  rw [ite_eq_left (by decide)]
  change Finishes { pc := entry + 812, regs := _, mem := copyMemory r m } _
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    812 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ codeOut)
    ((Text.readText (by decide) codeOut 812 4 (by decide)).trans (by decide))
  simp (config := { decide := true }) only [execute, reg, put_apply, ↓reduceIte]
  simp only [and_true]
  have retZero : r 1 + (0 : Word) = r 1 := by bv_decide
  rw [retZero]
  exact v.aligned

/-- On the forward one-byte path, the linked Go copier writes exactly the
source byte, increments both pointers, exhausts the length, and retires RET. -/
theorem copies_one_byte_forward_and_returns (r : Nat → Word) (m : Memory)
    (code : Text.Mapped entry image m)
    (forward : (r 10).toNat < (r 11).toNat)
    (oneByte : r 12 = 1)
    (codeSafe : DisjointRead (r 10) 1 entry image.size)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s =>
      s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = r 10 + 1 ∧ s.regs 11 = r 11 + 1 ∧ s.regs 12 = 0 ∧
      s.regs 14 = (m (r 11)).signExtend 64 ∧ s.mem = copyMemory r m) := by
  have codeOut : Text.Mapped entry image (copyMemory r m) :=
    code.afterStore 1 ((m (r 11)).signExtend 64) codeSafe
  symbol_step (entry, image, code) 0 4 (.beq 10 11 812)
  have distinct : r 10 ≠ r 11 := by
    intro equal
    have impossible := forward
    rw [equal] at impossible
    exact (Nat.lt_irrefl _ impossible)
  rw [ite_eq_right (fun equal => distinct (beq_iff_eq.mp equal))]
  symbol_step (entry, image, code) 4 4 (.beq 12 0 808)
  rw [oneByte]
  symbol_step (entry, image, code) 8 4 (.bltu 11 10 406)
  have notBackward : ¬ (r 11).toNat < (r 10).toNat :=
    Nat.not_lt_of_ge (Nat.le_of_lt forward)
  simp only [decide_eq_false notBackward]
  change Finishes { pc := entry + 12, regs := r, mem := m } _
  symbol_step (entry, image, code) 12 2 (.addi 9 0 8)
  change Finishes { pc := entry + 14, regs := _, mem := m } _
  symbol_step (entry, image, code) 14 4 (.blt 12 9 330)
  rw [oneByte]
  rw [ite_eq_left (by decide)]
  symbol_step (entry, image, code) 344 2 (.addi 9 0 4)
  symbol_step (entry, image, code) 346 4 (.blt 12 9 46)
  rw [oneByte]
  rw [ite_eq_left (by decide)]
  symbol_step (entry, image, code) 392 4 (.beq 12 0 420)
  rw [oneByte]
  rw [ite_eq_right (by decide)]
  symbol_step (entry, image, code) 396 4 (.lb 14 11 0)
  symbol_step (entry, image, code) 400 4 (.sb 10 14 0)
  change Finishes { pc := entry + 404, regs := _, mem := copyMemory r m } _
  symbol_step (entry, image, codeOut) 404 2 (.addi 10 10 1)
  symbol_step (entry, image, codeOut) 406 2 (.addi 11 11 1)
  symbol_step (entry, image, codeOut) 408 2 (.addi 12 12 (-1))
  symbol_step (entry, image, codeOut) 410 4 (.jal 0 (-18))
  symbol_step (entry, image, codeOut) 392 4 (.beq 12 0 420)
  rw [oneByte]
  rw [ite_eq_left (by decide)]
  change Finishes { pc := entry + 812, regs := _, mem := copyMemory r m } _
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    812 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ codeOut)
    ((Text.readText (by decide) codeOut 812 4 (by decide)).trans (by decide))
  simp (config := { decide := true }) only [execute, reg, put_apply, ↓reduceIte]
  simp only [and_true]
  have retZero : r 1 + (0 : Word) = r 1 := by bv_decide
  rw [retZero]
  exact aligned

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.Memmove
