import BtcVerified.Impl.Btcd.RiscV.FlushWorkPrefix

/-!
  # Resetting the Go write-barrier buffer cursor

  This leaf continues the ordinary `runtime.wbBufFlush1` successor selected
  when the computed word count is at most 512. It stops after the first
  P-local heap write and before the global shading-flag read.

  Checked claims:
  * The linked instructions save two registers on the stack and reset P's buffer cursor.
  * The exact register file and all three ordered stores are stated at +78.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- The two stack spills followed by the reset of P's buffer cursor. -/
def ordinaryPrefixMemory (r : Nat → Word) (m : Memory) (p : Word) : Memory :=
  store64 (store64 (store64 m (r 2 + 104) (r 10)) (r 2 + 56) (r 5))
    (nextSlot p) 0

/-- From the ordinary capacity successor, the linked code saves x10 and x5,
then resets the P-local write-barrier cursor before reading the shading flag. -/
theorem resets_buffer_cursor (r : Nat → Word) (m : Memory) (p : Word)
    (mapped : Text.Mapped entry image m)
    (pReg : r 10 = p)
    (textSafe : DisjointRead (r 2) 112 entry image.size) :
    Arrives ⟨entry + 66, r, m⟩ (fun s =>
      s = ⟨entry + 78, put r 31 (p + 0x2000), ordinaryPrefixMemory r m p⟩ ∧
      readLE s.mem (nextSlot p) 8 = 0) := by
  have firstMapped := mapped.afterStore 8 (r 10)
    (textSafe.storeField 104 8 (by decide))
  have secondMapped := firstMapped.afterStore 8 (r 5)
    (textSafe.storeField 56 8 (by decide))
  symbol_step (entry, image, mapped) 66 2 (.sd 2 10 104)
  symbol_step (entry, image, firstMapped) 68 2 (.sd 2 5 56)
  symbol_step (entry, image, secondMapped) 70 2 (.lui 31 0x2000)
  symbol_step (entry, image, secondMapped) 72 2 (.add 31 31 10)
  symbol_step (entry, image, secondMapped) 74 4 (.sd 31 0 0x550)
  rw [pReg]
  rw [show (0x2000 : Word) + p + 0x550 = nextSlot p by rfl]
  refine ⟨_, .refl, ?_, ?_⟩
  · simp only [ordinaryPrefixMemory, pReg]
    have regs : put (put r 31 0x2000) 31 (0x2000 + p) =
        put r 31 (p + 0x2000) := by
      funext i
      by_cases h : i = 31 <;> simp [put_apply, h, BitVec.add_comm]
    rw [regs]
    rw [show entry + 74#64 + 4#64 = entry + 78 by decide]
    rfl
  · exact readLE_store64 _ _ _

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
