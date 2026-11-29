import BtcVerified.Impl.Btcd.RiscV.FlushWorkOrdinary

/-!
  # Go buffer processor shading-flag branch

  From the ordinary cursor-reset boundary, the linked processor reads its
  global shading byte and chooses whether to enter the shading loop. This
  leaf stops at the conditional's successor before either path changes
  memory or iterates over buffered pointers.

  Checked claims:
  * The actual load reads the global byte at its linked PC-relative address.
  * Zero and nonzero bytes select +100 and +124, respectively, with exact
    registers and unchanged memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- Address of the byte loaded by the linked processor before shading. -/
def shadeFlagAddress : Word := entry + 78 + 0xad0000 + 0x74f

/-- From the cursor-reset boundary, the linked instructions load the global
shading byte, form the buffer's first-pointer address, and branch to +100 for
zero or +124 for nonzero. Neither successor has modified memory yet. -/
theorem selects_shading_path (r : Nat → Word) (m : Memory) (p flag : Word)
    (mapped : Text.Mapped entry image m)
    (pReg : r 10 = p)
    (flagValue : readLE m shadeFlagAddress 1 = flag) :
    Arrives ⟨entry + 78, r, m⟩ (fun s =>
      s.pc = (if flag = 0 then entry + 100 else entry + 124) ∧
      s.regs = put (put (put r 7 flag) 31 0x2560) 11 (bufferStart p) ∧
      s.mem = m) := by
  symbol_step (entry, image, mapped) 78 4 (.auipc 7 0xad0000)
  symbol_step (entry, image, mapped) 82 4 (.load 7 7 1 0x74f)
  rw [show entry + 78#64 + 0xad0000 + 0x74f = shadeFlagAddress by rfl,
    flagValue]
  symbol_step (entry, image, mapped) 86 2 (.lui 31 0x2000)
  symbol_step (entry, image, mapped) 88 4 (.addiw 31 31 0x560)
  symbol_step (entry, image, mapped) 92 4 (.add 11 10 31)
  rw [pReg]
  symbol_step (entry, image, mapped) 96 4 (.bne 7 0 28)
  rw [show (((0x2000 : Word) + 0x560).truncate 32).signExtend 64 = 0x2560 by decide]
  refine ⟨_, .refl, ?_, ?_, rfl⟩
  · simp only [BitVec.ofNat_eq_ofNat, bne_iff_ne, ne_eq, ite_not]
    split_ifs <;> decide
  · funext i
    by_cases i7 : i = 7 <;> by_cases i11 : i = 11 <;>
      by_cases i31 : i = 31 <;>
      simp [put_apply, i7, i11, i31, bufferStart]

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
