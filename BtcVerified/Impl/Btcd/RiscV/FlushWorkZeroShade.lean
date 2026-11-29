import BtcVerified.Impl.Btcd.RiscV.FlushWorkShadeBranch

/-!
  # Go buffer processor with shading disabled

  After the linked global shading flag selects the zero branch, the processor
  saves its buffer bounds and initializes its scan registers. This leaf stops
  at the shared scan loop header, before reading any buffered pointer.

  Checked claims:
  * The zero-shading path reaches `wbBufFlush1+184` in finite steps.
  * It makes exactly two stack writes and preserves the rest of memory.
  * The complete register file at the loop header is specified.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- The two ordered stack spills made before the zero-shading scan loop. -/
def zeroShadeMemory (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 m (r 2 + 88) (r 11)) (r 2 + 72) (r 10 + 0x1258)

/-- With shading disabled, the linked processor initializes its scan registers
and jumps to the common loop header without reading or shading a pointer. -/
theorem zero_shade_reaches_scan_header (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (stackSafe : DisjointRead (r 2) 96 entry image.size) :
    Arrives ⟨entry + 100, r, m⟩ (fun s =>
      s.pc = entry + 184 ∧
      s.regs = put (put (put (put (put r 31 0x1258) 7 (r 10 + 0x1258))
        8 (r 11)) 9 0) 12 0 ∧
      s.mem = zeroShadeMemory r m) := by
  have firstMapped := mapped.afterStore 8 (r 11)
    (stackSafe.storeField 88 8 (by decide))
  have secondMapped := firstMapped.afterStore 8 (r 10 + 0x1258)
    (stackSafe.storeField 72 8 (by decide))
  symbol_step (entry, image, mapped) 100 2 (.sd 2 11 88)
  symbol_step (entry, image, firstMapped) 102 2 (.lui 31 0x1000)
  symbol_step (entry, image, firstMapped) 104 4 (.addiw 31 31 0x258)
  symbol_step (entry, image, firstMapped) 108 4 (.add 7 10 31)
  symbol_step (entry, image, firstMapped) 112 2 (.sd 2 7 72)
  symbol_step (entry, image, secondMapped) 114 2 (.add 8 0 11)
  symbol_step (entry, image, secondMapped) 116 2 (.addi 9 0 0)
  symbol_step (entry, image, secondMapped) 118 2 (.addi 12 0 0)
  symbol_step (entry, image, secondMapped) 120 4 (.jal 0 64)
  refine ⟨_, .refl, ?_, ?_, ?_⟩
  · change entry + 120#64 + 64 = entry + 184
    decide
  · funext i
    by_cases i31 : i = 31 <;> by_cases i7 : i = 7 <;>
      by_cases i8 : i = 8 <;> by_cases i9 : i = 9 <;>
        by_cases i12 : i = 12 <;>
          simp [put_apply, i31, i7, i8, i9, i12]
  · rfl

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
