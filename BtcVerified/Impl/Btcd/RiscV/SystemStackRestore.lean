import BtcVerified.Impl.Btcd.RiscV.SystemStack
import BtcVerified.Impl.Btcd.RiscV.SystemStackSwitch

/-!
  # Returning from the scheduler stack

  At systemstack +74, x27 identifies the active goroutine on the scheduler
  stack. The linked continuation follows its machine to m.curg and restores
  the user stack from that goroutine's scheduler state. Its inputs describe
  memory at the continuation PC.

  Checked claims:
  * The non-cgo restoration path retires the linked RET with the original user
    stack pointer, return PC and goroutine restored.
  * Its sole memory write clears the user's saved scheduler stack pointer.
    The caller's return-address spill survives the clear.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SystemStack

set_option maxRecDepth 8192

/-- From the callback's return PC, systemstack switches to m.curg, restores
the user stack and retires RET to the caller. It clears the saved scheduler
stack pointer, preserves the caller's spilled return address, and specifies
the entire register file and memory at return. -/
theorem returns_from_callback (r : Nat → Word) (m : Memory) (machine user sp ra : Word)
    (mapped : Text.Mapped entry image m) (helper : Text.Mapped SaveG.entry SaveG.image m)
    (flag : m cgoFlag = 0) (machinePtr : readLE m (r 27 + 48) 8 = machine)
    (current : readLE m (machine + 184) 8 = user)
    (savedStack : readLE m (user + 56) 8 = frame sp)
    (savedReturn : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (codeSafe : Apart (user + 56) entry image.size)
    (returnSafe : Apart (user + 56) (frame sp) 8) :
    Finishes ⟨entry + 74, r, m⟩ (fun s => s.pc = ra ∧
      s.regs = put (put (put (put (put r 5 machine) 27 user) 31 0) 2 sp) 1 ra ∧
      s.mem = store64 m (user + 56) 0 ∧ readLE s.mem (user + 56) 8 = 0 ∧
      readLE s.mem (frame sp) 8 = ra) := by
  have cleared := mapped.afterStore 8 0 codeSafe
  have loadRA := (returnSafe.read_store m 0).trans savedReturn
  symbol_step (entry, image, mapped) 74 4 (.load 5 27 8 48)
  rw [machinePtr]
  symbol_step (entry, image, mapped) 78 4 (.load 27 5 8 184)
  rw [current]
  symbol_step (entry, image, mapped) 82 4 (.jal 1 0x241e)
  change Finishes ⟨SaveG.entry, _, m⟩ _
  apply Finishes.prepend (saves_g_without_cgo _ m helper flag (by
    change (entry + 86) &&& ~~~1 = entry + 86
    decide))
  symbol_step (entry, image, mapped) 86 4 (.load 2 27 8 56)
  rw [savedStack]
  symbol_step (entry, image, mapped) 90 4 (.sd 27 0 56)
  symbol_step (entry, image, cleared) 94 2 (.load 1 2 8 0)
  rw [loadRA]
  symbol_step (entry, image, cleared) 96 2 (.addi 2 2 8)
  rw [show frame sp + 8 = sp by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _]
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    98 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ cleared)
    ((Text.readText (by decide) cleared 98 4 (by decide)).trans (by decide))
  refine ⟨by simpa [execute, reg, put] using aligned, ?_, rfl, readLE_store64 _ _ _, loadRA⟩
  funext i
  simp (config := { contextual := true }) [execute, put]
  grind only

end BtcVerified.Impl.Btcd.RiscV.SystemStack
