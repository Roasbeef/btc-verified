import BtcVerified.Impl.Btcd.RiscV.FlushTargets
import BtcVerified.Impl.Btcd.RiscV.WriteBarrier
import BtcVerified.Impl.Btcd.RiscV.SystemStackImage
import BtcVerified.Impl.Btcd.RiscV.SystemStackSaveImage
import BtcVerified.Impl.Btcd.RiscV.SystemStackGlobals
import BtcVerified.Impl.Btcd.RiscV.SaveGImage

/-!
  # Saving a user goroutine and entering the system stack

  The switch records the unwind PC and the current stack pointer in the
  goroutine's scheduler fields. The non-cgo save_g helper reads the runtime
  flag and returns without a TLS write.

  Checked claims:
  * With an empty scheduler context, the save helper records the three
    scheduler fields and returns to its caller.
  * With a zero live cgo flag, save_g returns with its scratch register cleared.
  * The switch installs g0 and its saved stack and dispatches the linked callback.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SystemStack

set_option maxRecDepth 8192

/-- Memory after writing the scheduler PC, saved stack pointer and zero link. -/
def savedSchedule (g sp : Word) (m : Memory) : Memory :=
  store64 (store64 (store64 m (g + 64) (marker + 8)) (g + 56) sp) (g + 88) 0

/-- A zero scheduler context lets the linked save helper return. It records
the marker PC, stack pointer and zero link, and changes only x31 among registers. -/
theorem saves_schedule (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped Save.entry Save.image m)
    (safe : DisjointRead (r 27) 96 Save.entry Save.image.size)
    (ctx : readLE m (r 27 + 80) 8 = 0) (aligned : r 1 &&& ~~~1 = r 1) :
    Reaches ⟨Save.entry, r, m⟩ ⟨r 1, put r 31 0, savedSchedule (r 27) (r 2) m⟩ := by
  have code1 := mapped.afterStore 8 (marker + 8) (safe.storeField 64 8 (by decide))
  have code2 := code1.afterStore 8 (r 2) (safe.storeField 56 8 (by decide))
  have code3 := code2.afterStore 8 0 (safe.storeField 88 8 (by decide))
  have keep {dst : Word} (off : ∀ i : Fin 8, 8 ≤ (80 + BitVec.ofNat 64 i.val - dst).toNat) :
      Apart (r 27 + dst) (r 27 + 80) 8 := DisjointRead.atOffsets _ off
  have load : readLE (savedSchedule (r 27) (r 2) m) (r 27 + 80) 8 = 0 := by
    unfold savedSchedule
    rw [(keep (dst := 88) (by decide +kernel)).read_store,
      (keep (dst := 56) (by decide +kernel)).read_store,
      (keep (dst := 64) (by decide +kernel)).read_store, ctx]
  suffices h : Arrives ⟨Save.entry, r, m⟩
      (fun s => s = ⟨r 1, put r 31 0, savedSchedule (r 27) (r 2) m⟩) by
    obtain ⟨_, steps, rfl⟩ := h
    exact steps
  symbol_step (Save.entry, Save.image, mapped) 0 4 (.auipc 31 0)
  symbol_step (Save.entry, Save.image, mapped) 4 4 (.addi 31 31 0x1b8)
  symbol_step (Save.entry, Save.image, mapped) 8 2 (.addi 31 31 8)
  symbol_step (Save.entry, Save.image, mapped) 10 4 (.sd 27 31 64)
  symbol_step (Save.entry, Save.image, code1) 14 4 (.sd 27 2 56)
  symbol_step (Save.entry, Save.image, code2) 18 4 (.sd 27 0 88)
  symbol_step (Save.entry, Save.image, code3) 22 4 (.load 31 27 8 80)
  change Arrives ⟨_, put _ 31 (readLE (savedSchedule (r 27) (r 2) m) (r 27 + 80) 8), _⟩ _
  rw [load]
  symbol_step (Save.entry, Save.image, code3) 26 4 (.beq 0 31 8)
  symbol_step (Save.entry, Save.image, code3) 34 4 (.jalr 0 1 0)
  simp only [BitVec.add_zero, aligned]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { contextual := true }) [put]

/-- On the non-cgo path the live zero flag makes save_g return with no stores.
It clears x31 and leaves the rest of the register file intact. -/
theorem saves_g_without_cgo (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped SaveG.entry SaveG.image m) (flag : m cgoFlag = 0)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Reaches ⟨SaveG.entry, r, m⟩ ⟨r 1, put r 31 0, m⟩ := by
  suffices h : Arrives ⟨SaveG.entry, r, m⟩ (fun s => s = ⟨r 1, put r 31 0, m⟩) by
    obtain ⟨_, steps, rfl⟩ := h
    exact steps
  symbol_step (SaveG.entry, SaveG.image, mapped) 0 4 (.auipc 31 0xa9a000)
  symbol_step (SaveG.entry, SaveG.image, mapped) 4 4 (.lb 31 31 (-0x764))
  change Arrives ⟨_, put _ 31 ((m cgoFlag).signExtend 64), _⟩ _
  rw [flag]
  symbol_step (SaveG.entry, SaveG.image, mapped) 8 4 (.beq 31 0 20)
  symbol_step (SaveG.entry, SaveG.image, mapped) 28 4 (.jalr 0 1 0)
  simp only [BitVec.add_zero, aligned]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { contextual := true }) [put]

/-- Register state at the callback after switching to the scheduler stack. -/
def switchedRegs (r : Nat → Word) (sp : Word) : Nat → Word :=
  put (put (put (put (put (put r 27 (r 6)) 31 0) 5 sp) 2 sp)
    6 WriteBarrier.Flush.callbackEntry) 1 (entry + 74)

/-- After saving the user goroutine, the machine changes to g0 and its saved
stack pointer, reads the function descriptor and calls its entry. The
non-cgo helper preserves memory, and x1 points to the restoration sequence. -/
theorem dispatch_after_save (r : Nat → Word) (m : Memory) (sp : Word)
    (mapped : Text.Mapped entry image m) (helper : Text.Mapped SaveG.entry SaveG.image m)
    (flag : m cgoFlag = 0) (stack : readLE m (r 6 + 56) 8 = sp)
    (descriptor : r 26 = WriteBarrier.Flush.callbackDescriptor)
    (callback : readLE m WriteBarrier.Flush.callbackDescriptor 8 =
      WriteBarrier.Flush.callbackEntry) :
    Reaches ⟨entry + 54, r, m⟩ ⟨WriteBarrier.Flush.callbackEntry, switchedRegs r sp, m⟩ := by
  suffices h : Arrives ⟨entry + 54, r, m⟩
      (fun s => s = ⟨WriteBarrier.Flush.callbackEntry, switchedRegs r sp, m⟩) by
    obtain ⟨_, steps, rfl⟩ := h
    exact steps
  symbol_step (entry, image, mapped) 54 2 (.add 27 0 6)
  rw [show (0 : Word) + r 6 = r 6 from BitVec.zero_add _]
  symbol_step (entry, image, mapped) 56 4 (.jal 1 0x2438)
  change Arrives ⟨SaveG.entry, _, m⟩ _
  apply Arrives.prepend (saves_g_without_cgo _ m helper flag (by
    change (entry + 56 + 4) &&& ~~~1 = entry + 56 + 4
    decide))
  symbol_step (entry, image, mapped) 60 4 (.load 5 27 8 56)
  rw [stack]
  symbol_step (entry, image, mapped) 64 2 (.add 2 0 5)
  symbol_step (entry, image, mapped) 66 4 (.load 6 26 8 0)
  simp only [descriptor, callback]
  symbol_step (entry, image, mapped) 70 4 (.jalr 1 6 0)
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { contextual := true }) [switchedRegs, put, entry]

end BtcVerified.Impl.Btcd.RiscV.SystemStack
