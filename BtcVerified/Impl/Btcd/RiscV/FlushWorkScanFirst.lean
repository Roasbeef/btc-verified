import BtcVerified.Impl.Btcd.RiscV.FlushWorkZeroShade
import Std.Tactic.BVDecide

/-!
  # Zero pointers in the Go buffer scan

  The zero-shading continuation enters the shared scan header with an index,
  occupied word count, and pointer into P's inline write-barrier buffer. This
  leaf follows a zero-valued slot through the skip. For three zero words it
  composes those iterations and reaches the count-equality exit branch.

  Checked claims:
  * With three represented words and index zero, the linked header reads the
    first word, identifies zero as below the pointer threshold, and skips it.
  * The next header has index one and a pointer advanced by eight bytes;
    memory is unchanged.
  * Three zero words advance the scan index to three and take the linked
    count-equality branch to +648, without changing memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- On a represented three-word buffer whose first word is zero, the linked
scanner skips that word and reaches its header again with index one. -/
theorem skips_first_zero_word (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (count : r 5 = 3)
    (index : r 12 = 0)
    (cursor : r 8 = bufferStart (r 10))
    (firstWord : readLE m (bufferStart (r 10)) 8 = 0) :
    Arrives ⟨entry + 184, r, m⟩ (fun s =>
      s.pc = entry + 184 ∧ s.mem = m ∧
      s.regs = put (put (put (put r 14 0) 13 0x1000)
        8 (bufferStart (r 10) + 8)) 12 1) := by
  symbol_step (entry, image, mapped) 184 4 (.bge 12 5 464)
  rw [count, index]
  simp only [decide_eq_true_eq, BitVec.toInt_ofNat]
  rw [ite_eq_right (by decide)]
  symbol_step (entry, image, mapped) 188 2 (.load 14 8 8 0)
  rw [cursor, firstWord]
  symbol_step (entry, image, mapped) 190 2 (.lui 13 0x1000)
  symbol_step (entry, image, mapped) 192 4 (.bltu 14 13 (-12))
  symbol_step (entry, image, mapped) 180 2 (.addi 8 8 8)
  symbol_step (entry, image, mapped) 182 2 (.addi 12 12 1)
  refine ⟨_, .refl, ?_, rfl, ?_⟩
  · change entry + 182#64 + 2 = entry + 184
    decide
  · funext i
    by_cases h14 : i = 14 <;> by_cases h13 : i = 13 <;>
      by_cases h8 : i = 8 <;> by_cases h12 : i = 12 <;>
        simp [put_apply, h14, h13, h8, h12, cursor, index]

/-- Complete register file after skipping one zero buffer word. -/
def zeroSkipRegs (r : Nat → Word) (i : Word) : Nat → Word :=
  put (put (put (put r 14 0) 13 0x1000) 8 (r 8 + 8)) 12 (i + 1)

/-- A zero buffered word at any of the first three positions advances the
linked scan pointer and index without changing memory. -/
theorem skips_zero_word (r : Nat → Word) (m : Memory) (i : Word)
    (mapped : Text.Mapped entry image m)
    (count : r 5 = 3)
    (index : r 12 = i)
    (beforeEnd : i.toInt < 3)
    (word : readLE m (r 8) 8 = 0) :
    Arrives ⟨entry + 184, r, m⟩ (fun s =>
      s.pc = entry + 184 ∧ s.mem = m ∧
      s.regs = zeroSkipRegs r i) := by
  symbol_step (entry, image, mapped) 184 4 (.bge 12 5 464)
  rw [count, index]
  simp only [decide_eq_true_eq, BitVec.toInt_ofNat]
  norm_num at *
  have hmod : Int.bmod 3 18446744073709551616 = 3 := by decide
  rw [ite_eq_right (by omega)]
  symbol_step (entry, image, mapped) 188 2 (.load 14 8 8 0)
  rw [word]
  symbol_step (entry, image, mapped) 190 2 (.lui 13 0x1000)
  symbol_step (entry, image, mapped) 192 4 (.bltu 14 13 (-12))
  symbol_step (entry, image, mapped) 180 2 (.addi 8 8 8)
  symbol_step (entry, image, mapped) 182 2 (.addi 12 12 1)
  refine ⟨_, .refl, ?_, rfl, ?_⟩
  · change entry + 182#64 + 2 = entry + 184
    decide
  · funext register
    by_cases h14 : register = 14 <;> by_cases h13 : register = 13 <;>
      by_cases h8 : register = 8 <;> by_cases h12 : register = 12 <;>
        simp [zeroSkipRegs, put_apply, h14, h13, h8, h12, index]

/-- Complete register file after the first three zero buffer words are skipped. -/
def afterThreeZeros (r : Nat → Word) : Nat → Word :=
  zeroSkipRegs (zeroSkipRegs (zeroSkipRegs r 0) 1) 2

/-- Three zero buffered words are skipped by three finite linked loop
iterations, then the count-equality branch reaches the scan exit at +648. -/
theorem three_zero_words_reach_exit (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (count : r 5 = 3)
    (index : r 12 = 0)
    (cursor : r 8 = bufferStart (r 10))
    (first : readLE m (bufferStart (r 10)) 8 = 0)
    (second : readLE m (bufferStart (r 10) + 8) 8 = 0)
    (third : readLE m (bufferStart (r 10) + 16) 8 = 0) :
    Arrives ⟨entry + 184, r, m⟩ (fun s =>
      s.pc = entry + 648 ∧ s.mem = m ∧ s.regs = afterThreeZeros r) := by
  let r1 := zeroSkipRegs r 0
  let r2 := zeroSkipRegs r1 1
  let r3 := zeroSkipRegs r2 2
  have firstAtCursor : readLE m (r 8) 8 = 0 := by simpa [cursor] using first
  obtain ⟨s1, path1, pc1, mem1, regs1⟩ :=
    skips_zero_word r m 0 mapped count index (by decide) firstAtCursor
  have state1 : s1 = ⟨entry + 184, r1, m⟩ := by
    cases s1 with
    | mk pc regs mem =>
        cases pc1
        cases regs1
        cases mem1
        rfl
  subst s1
  have count1 : r1 5 = 3 := by simp [r1, zeroSkipRegs, put_apply, count]
  have index1 : r1 12 = 1 := by simp [r1, zeroSkipRegs, put_apply]
  have cursor1 : r1 8 = bufferStart (r 10) + 8 := by
    simp [r1, zeroSkipRegs, put_apply, cursor]
  have secondAtCursor : readLE m (r1 8) 8 = 0 := by simpa [cursor1] using second
  obtain ⟨s2, path2, pc2, mem2, regs2⟩ :=
    skips_zero_word r1 m 1 mapped count1 index1 (by decide) secondAtCursor
  have state2 : s2 = ⟨entry + 184, r2, m⟩ := by
    cases s2 with
    | mk pc regs mem =>
        cases pc2
        cases regs2
        cases mem2
        rfl
  subst s2
  have count2 : r2 5 = 3 := by simp [r2, zeroSkipRegs, put_apply, count1]
  have index2 : r2 12 = 2 := by simp [r2, zeroSkipRegs, put_apply]
  have cursor2 : r2 8 = bufferStart (r 10) + 16 := by
    simp only [r2, zeroSkipRegs, put_apply, ↓reduceIte]
    rw [cursor1]
    bv_decide
  have thirdAtCursor : readLE m (r2 8) 8 = 0 := by simpa [cursor2] using third
  obtain ⟨s3, path3, pc3, mem3, regs3⟩ :=
    skips_zero_word r2 m 2 mapped count2 index2 (by decide) thirdAtCursor
  have state3 : s3 = ⟨entry + 184, r3, m⟩ := by
    cases s3 with
    | mk pc regs mem =>
        cases pc3
        cases regs3
        cases mem3
        rfl
  subst s3
  have count3 : r3 5 = 3 := by simp [r3, zeroSkipRegs, put_apply, count2]
  have index3 : r3 12 = 3 := by simp [r3, zeroSkipRegs, put_apply]
  have exit : Arrives ⟨entry + 184, r3, m⟩ (fun s =>
      s.pc = entry + 648 ∧ s.mem = m ∧ s.regs = afterThreeZeros r) := by
    symbol_step (entry, image, mapped) 184 4 (.bge 12 5 464)
    rw [index3, count3]
    simp only [decide_eq_true_eq, BitVec.toInt_ofNat]
    rw [ite_eq_left (by decide)]
    refine ⟨_, .refl, ?_, rfl, ?_⟩
    · change entry + 184#64 + 464 = entry + 648
      decide
    · rfl
  exact Arrives.prepend path1 (Arrives.prepend path2 (Arrives.prepend path3 exit))

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
