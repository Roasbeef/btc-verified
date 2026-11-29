import BtcVerified.Impl.Btcd.RiscV.FlushWorkScanFirst

/-!
  # Calling from the zero-word scan exit

  The scan's count-equality branch reaches `runtime.wbBufFlush1+648`. With
  shading disabled, x9 is zero, so the unsigned branch at +648 falls through.
  The linked instructions pass the saved buffer bounds to the next call at
  +658. This leaf stops at that call, before making any claim about its callee.

  Checked claims:
  * From +648, the zero-shading path calls the linked target at 0x3fba0.
  * Three zero buffer words reach that call from the scan header at +184.
  * The call changes no memory, and the two saved frame words remain readable.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- Registers after the linked call following the zero-word scan exit. -/
def zeroExitCallRegs (r : Nat → Word) : Nat → Word :=
  put (put (put (put r 10 (r 7)) 12 (r 9)) 13 (r 6)) 1 (entry + 662)

/-- The two words spilled before the scan can be read back from the frame:
the original buffer cursor at +88 and its upper bound at +72. -/
theorem zero_shade_saved_frame (r : Nat → Word) (m : Memory) :
    readLE (zeroShadeMemory r m) (r 2 + 88) 8 = r 11 ∧
    readLE (zeroShadeMemory r m) (r 2 + 72) 8 = r 10 + 0x1258 := by
  simp (disch := decide) only [zeroShadeMemory, DisjointRead.read_field,
    readLE_store64, and_self]

/-- With x9 zero, the linked scan exit passes x7, x9, and x6 as call
arguments in x10, x12, and x13 and links back to +662. The saved frame
words at +72 and +88 and all other memory remain unchanged. -/
theorem calls_from_zero_scan_exit (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m) (zeroShade : r 9 = 0) :
    Arrives ⟨entry + 648, r, m⟩ (fun s =>
      s.pc = 0x3fba0 ∧ s.regs = zeroExitCallRegs r ∧ s.mem = m ∧
      readLE s.mem (r 2 + 72) 8 = readLE m (r 2 + 72) 8 ∧
      readLE s.mem (r 2 + 88) 8 = readLE m (r 2 + 88) 8) := by
  symbol_step (entry, image, mapped) 648 4 (.bltu 6 9 38)
  rw [zeroShade]
  symbol_step (entry, image, mapped) 652 2 (.add 10 0 7)
  symbol_step (entry, image, mapped) 654 2 (.add 12 0 9)
  symbol_step (entry, image, mapped) 656 2 (.add 13 0 6)
  symbol_step (entry, image, mapped) 658 4 (.jal 1 (-0xbd2a))
  refine ⟨_, .refl, ?_, ?_, rfl, rfl, rfl⟩
  · change entry + 658#64 + (-0xbd2a) = 0x3fba0
    decide
  · funext i
    rw [show entry + 658#64 + 4#64 = entry + 662 by decide]
    simp (config := { contextual := true }) [zeroExitCallRegs, put, zeroShade]

/-- Three zero words in the represented buffer reach the next linked call
with the complete register file and saved frame reads unchanged. -/
theorem three_zero_words_reach_call (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (count : r 5 = 3) (index : r 12 = 0)
    (cursor : r 8 = bufferStart (r 10)) (zeroShade : r 9 = 0)
    (first : readLE m (bufferStart (r 10)) 8 = 0)
    (second : readLE m (bufferStart (r 10) + 8) 8 = 0)
    (third : readLE m (bufferStart (r 10) + 16) 8 = 0) :
    Arrives ⟨entry + 184, r, m⟩ (fun s =>
      s.pc = 0x3fba0 ∧ s.regs = zeroExitCallRegs (afterThreeZeros r) ∧ s.mem = m ∧
      readLE s.mem (r 2 + 72) 8 = readLE m (r 2 + 72) 8 ∧
      readLE s.mem (r 2 + 88) 8 = readLE m (r 2 + 88) 8) := by
  obtain ⟨s, path, pc, mem, regs⟩ :=
    three_zero_words_reach_exit r m mapped count index cursor first second third
  have state : s = ⟨entry + 648, afterThreeZeros r, m⟩ := by
    cases s with
    | mk pc' regs' mem' =>
        cases pc
        cases regs
        cases mem
        rfl
  subst s
  have zero : (afterThreeZeros r) 9 = 0 := by
    simp [afterThreeZeros, zeroSkipRegs, put_apply, zeroShade]
  have tail := calls_from_zero_scan_exit (afterThreeZeros r) m mapped zero
  simpa [afterThreeZeros, zeroSkipRegs, put_apply] using Arrives.prepend path tail

/-- When the scan starts with the two zero-shading spills, the three-zero-word
path reaches the call with their original values still readable in the frame. -/
theorem three_zero_words_reach_call_with_saved_frame
    (r q : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image (zeroShadeMemory q m))
    (count : r 5 = 3) (index : r 12 = 0)
    (cursor : r 8 = bufferStart (r 10)) (zeroShade : r 9 = 0)
    (first : readLE (zeroShadeMemory q m) (bufferStart (r 10)) 8 = 0)
    (second : readLE (zeroShadeMemory q m) (bufferStart (r 10) + 8) 8 = 0)
    (third : readLE (zeroShadeMemory q m) (bufferStart (r 10) + 16) 8 = 0) :
    Arrives ⟨entry + 184, r, zeroShadeMemory q m⟩ (fun s =>
      s.pc = 0x3fba0 ∧ s.regs = zeroExitCallRegs (afterThreeZeros r) ∧
      s.mem = zeroShadeMemory q m ∧
      readLE s.mem (q 2 + 88) 8 = q 11 ∧
      readLE s.mem (q 2 + 72) 8 = q 10 + 0x1258) := by
  obtain ⟨s, path, pc, regs, mem, _, _⟩ :=
    three_zero_words_reach_call r (zeroShadeMemory q m) mapped count index
      cursor zeroShade first second third
  have saved := zero_shade_saved_frame q m
  exact ⟨s, path, pc, regs, mem, mem ▸ saved.1, mem ▸ saved.2⟩

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
