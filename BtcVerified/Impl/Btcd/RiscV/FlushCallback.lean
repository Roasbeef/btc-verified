import BtcVerified.Impl.Btcd.RiscV.BarrierFlush
import BtcVerified.Impl.Btcd.RiscV.FlushCallbackImage
import BtcVerified.Impl.Btcd.RiscV.FlushWorkImage

/-!
  # The Go write-barrier flush callback

  The callback tests the active goroutine's stack guard, allocates a 16-byte
  frame, and passes g.m.p to runtime.wbBufFlush1. Its epilogue needs only the
  restored frame pointer and the return address saved there.

  Checked claims:
  * When the stack guard is below sp, the callback reaches wbBufFlush1 with P
    in x10 and a link to its epilogue. The only write saves its return address.
  * From the epilogue the linked RET restores the caller's stack pointer and
    returns to the saved address, preserving the supplied memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Callback

set_option maxRecDepth 8192

/-- With sufficient stack, the callback loads g.m.p into x10 and calls the
linked buffer processor with its return link at +38. The 16-byte frame saves
the caller's return address, and the final state specifies all registers. -/
theorem calls_buffer_processor (r : Nat → Word) (m : Memory) (machine p : Word)
    (mapped : Text.Mapped entry image m)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (textSafe : Apart (flushFrame (r 2)) entry image.size)
    (machinePtr : readLE m (r 27 + 48) 8 = machine)
    (machineSafe : Apart (flushFrame (r 2)) (r 27 + 48) 8)
    (proc : readLE m (machine + 208) 8 = p)
    (procSafe : Apart (flushFrame (r 2)) (machine + 208) 8) :
    Arrives ⟨entry, r, m⟩ (fun s => s.pc = Work.entry ∧
      s.regs = put (put (put (put (put r 6 (readLE m (r 27 + 16) 8)) 2 (flushFrame (r 2)))
        5 machine) 10 p) 1 (entry + 38) ∧
      s.mem = store64 m (flushFrame (r 2)) (r 1) ∧ readLE s.mem (flushFrame (r 2)) 8 = r 1) := by
  have code := mapped.afterStore 8 (r 1) textSafe
  have loadM := (machineSafe.read_store m (r 1)).trans machinePtr
  have loadP := (procSafe.read_store m (r 1)).trans proc
  symbol_step (entry, image, mapped) 0 4 (.load 6 27 8 16)
  symbol_step (entry, image, mapped) 4 4 (.bltu 6 2 12)
  rw [ite_eq_left (decide_eq_true room)]
  symbol_step (entry, image, mapped) 16 4 (.sd 2 1 (-16))
  symbol_step (entry, image, code) 20 2 (.addi 2 2 (-16))
  symbol_step (entry, image, code) 22 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (flushFrame (r 2)) (r 1)) (flushFrame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, code) 24 2 (.add 5 0 27)
  rw [show (0 : Word) + r 27 = r 27 from BitVec.zero_add _]
  symbol_step (entry, image, code) 26 4 (.load 5 5 8 48)
  rw [loadM]
  symbol_step (entry, image, code) 30 4 (.load 10 5 8 208)
  rw [loadP]
  symbol_step (entry, image, code) 34 4 (.jal 1 (-0x2ce52))
  refine ⟨_, .refl, rfl, ?_, rfl, readLE_store64 _ _ _⟩
  funext i
  simp (config := { contextual := true }) [flushFrame, put, entry]

/-- At +38, a restored callback frame containing the aligned caller address
lets the epilogue retire RET to that address with the original sp. It preserves
all memory and every other register. -/
theorem returns_from_processor (r : Nat → Word) (m : Memory) (sp ra : Word)
    (mapped : Text.Mapped entry image m) (stack : r 2 = flushFrame sp)
    (savedReturn : readLE m (flushFrame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨entry + 38, r, m⟩ (fun s => s.pc = ra ∧
      s.regs = put (put r 1 ra) 2 sp ∧ s.mem = m) := by
  symbol_step (entry, image, mapped) 38 2 (.load 1 2 8 0)
  rw [stack, savedReturn]
  symbol_step (entry, image, mapped) 40 2 (.addi 2 2 16)
  rw [stack, show flushFrame sp + 16 = sp by
    unfold flushFrame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    42 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ mapped)
    ((Text.readText (by decide) mapped 42 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put] using aligned, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Callback
