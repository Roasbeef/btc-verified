import BtcVerified.Impl.Btcd.RiscV.BarrierFlush
import BtcVerified.Impl.Btcd.RiscV.FlushWorkImage

/-!
  # Go write-barrier buffer processor prefix

  This leaf follows the sufficient-stack entry of `runtime.wbBufFlush1` only
  through its first capacity branch. It stops before either successor performs
  a heap action or call.

  Checked claims:
  * The linked entry spills the return address in its 96-byte frame, probes P,
    loads the write-barrier cursor, and computes its occupied word count.
  * The unsigned threshold comparison reaches +66 for at most 0x200 words and
    +714 for more than 0x200 words, with exact registers and memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- Address at which the buffer processor saves its return PC. -/
def frame (sp : Word) : Word := sp + (-96)

/-- Address of the first pointer slot in the Go P's inline write-barrier buffer. -/
def bufferStart (p : Word) : Word := p + 0x2560

/-- The occupied word count derived from the P-local write-barrier cursor. -/
def wordCount (p next : Word) : Word := (next - bufferStart p) >>> 3

/-- With sufficient stack, the linked buffer processor reaches the ordinary
successor at +66 when the occupied word count is at most 0x200, and the
oversize successor at +714 otherwise. Its only memory change is the return-PC
spill at the bottom of the 96-byte frame. -/
theorem reaches_capacity_branch (r : Nat → Word) (m : Memory) (p next probe : Word)
    (mapped : Text.Mapped entry image m)
    (room : (readLE m (r 27 + 24) 8).toNat < (r 2).toNat)
    (textSafe : Apart (frame (r 2)) entry image.size)
    (probeValue : readLE m p 8 = probe)
    (probeSafe : Apart (frame (r 2)) p 8)
    (cursor : readLE m (nextSlot p) 8 = next)
    (cursorSafe : Apart (frame (r 2)) (nextSlot p) 8) :
    Arrives ⟨entry, put r 10 p, m⟩ (fun s => s =
      ⟨if (0x200 : Word).toNat < (wordCount p next).toNat then
          entry + BitVec.ofNat 64 62 + 652 else entry + BitVec.ofNat 64 62 + 4,
       put (put (put (put (put (put (put (put (put r 10 p) 6 (readLE m (r 27 + 24) 8))
         2 (frame (r 2))) 31 0x2000) 5 (bufferStart p)) 31 (p + 0x2000))
         6 next) 5 (wordCount p next)) 6 0x200,
       store64 m (frame (r 2)) (r 1)⟩ ∧ readLE s.mem p 8 = probe) := by
  have code := mapped.afterStore 8 (r 1) textSafe
  have loadCursor := (cursorSafe.read_store m (r 1)).trans cursor
  symbol_step (entry, image, mapped) 0 4 (.load 6 27 8 24)
  symbol_step (entry, image, mapped) 4 4 (.bltu 6 2 16)
  rw [ite_eq_left (decide_eq_true room)]
  symbol_step (entry, image, mapped) 20 4 (.sd 2 1 (-96))
  symbol_step (entry, image, code) 24 2 (.addi 2 2 (-96))
  symbol_step (entry, image, code) 26 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, code) 28 4 (.lb 0 10 0)
  symbol_step (entry, image, code) 32 2 (.lui 31 0x2000)
  symbol_step (entry, image, code) 34 4 (.addiw 31 31 0x560)
  symbol_step (entry, image, code) 38 4 (.add 5 10 31)
  symbol_step (entry, image, code) 42 2 (.lui 31 0x2000)
  symbol_step (entry, image, code) 44 2 (.add 31 31 10)
  symbol_step (entry, image, code) 46 4 (.load 6 31 8 0x550)
  rw [show (0x2000 : Word) + p + 0x550 = nextSlot p by rfl]
  rw [loadCursor]
  symbol_step (entry, image, code) 50 4 (.sub 5 6 5)
  symbol_step (entry, image, code) 54 4 (.srli 5 5 3)
  symbol_step (entry, image, code) 58 4 (.addi 6 0 0x200)
  symbol_step (entry, image, code) 62 4 (.bltu 6 5 652)
  rw [show (0 : Word) + 0x200 = 0x200 from BitVec.zero_add _]
  rw [show (((0x2000 : Word) + 0x560).truncate 32).signExtend 64 = 0x2560 by decide]
  simp only [decide_eq_true_eq]
  refine ⟨_, .refl, ?_, (probeSafe.read_store m (r 1)).trans probeValue⟩
  congr 1
  funext i
  simp (config := { contextual := true }) [frame, wordCount, bufferStart, put, BitVec.add_comm]

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
