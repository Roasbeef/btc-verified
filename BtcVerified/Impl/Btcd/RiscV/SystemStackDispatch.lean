import BtcVerified.Impl.Btcd.RiscV.SystemStack
import BtcVerified.Impl.Btcd.RiscV.SystemStackSwitch

/-!
  # Calling the flush callback on the scheduler stack

  A user goroutine entering systemstack saves its caller's return address on
  its own stack and its scheduling state in g.sched. The non-cgo path then
  enters the callback on g0's stack. The code, stack pointer, live cgo flag,
  and function descriptor used along the path are read from entry memory.

  Checked claims:
  * The callback memory contains the caller's return address, the scheduler
    marker PC, the saved user stack pointer, and a zero scheduler link.
  * From the current user goroutine, systemstack reaches the linked callback
    with its exact register file and the four specified writes.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SystemStack

set_option maxRecDepth 8192

/-- The byte range is disjoint from the entry spill and the first 96 bytes of
the user goroutine, which contain the scheduler fields written by the switch. -/
def DisjointFromSwitch (r : Nat → Word) (a : Word) (n : Nat) : Prop :=
  Apart (frame (r 2)) a n ∧ DisjointRead (r 27) 96 a n

/-- Memory after systemstack spills its return address and saves g.sched. -/
def callbackMemory (r : Nat → Word) (m : Memory) : Memory :=
  savedSchedule (r 27) (frame (r 2)) (store64 m (frame (r 2)) (r 1))

private theorem afterScheduleRead {g a : Word} {n : Nat} (safe : DisjointRead g 96 a n)
    (sp : Word) (m : Memory) : readLE (savedSchedule g sp m) a n = readLE m a n :=
  ((safe.storeField 88 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 56 8 (by decide)).read_store _ _).trans <|
    (safe.storeField 64 8 (by decide)).read_store _ _

/-- Reads outside the spill and scheduler fields retain their entry values. -/
theorem read_callbackMemory {r : Nat → Word} {a : Word} {n : Nat}
    (safe : DisjointFromSwitch r a n) (m : Memory) :
    readLE (callbackMemory r m) a n = readLE m a n :=
  (afterScheduleRead safe.2 _ _).trans (safe.1.read_store _ _)

private theorem mappedCallback {r : Nat → Word} {a : Word} {bytes : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped a bytes m) (safe : DisjointFromSwitch r a bytes.size) :
    Text.Mapped a bytes (callbackMemory r m) := by
  have spill := mapped.afterStore 8 (r 1) safe.1
  have pc := spill.afterStore 8 (marker + 8) (safe.2.storeField 64 8 (by decide))
  have stack := pc.afterStore 8 (frame (r 2)) (safe.2.storeField 56 8 (by decide))
  exact stack.afterStore 8 0 (safe.2.storeField 88 8 (by decide))

/-- At callback entry the user stack holds the caller's return address and
g.sched holds the marker PC, the suspended stack pointer and a zero link. -/
theorem read_saved_schedule (r : Nat → Word) (m : Memory)
    (frameSafe : DisjointRead (r 27) 96 (frame (r 2)) 8) :
    let out := callbackMemory r m
    readLE out (frame (r 2)) 8 = r 1 ∧
    readLE out (r 27 + 64) 8 = marker + 8 ∧
    readLE out (r 27 + 56) 8 = frame (r 2) ∧ readLE out (r 27 + 88) 8 = 0 := by
  refine ⟨(afterScheduleRead frameSafe _ _).trans (readLE_store64 _ _ _), ?_⟩
  simp (disch := decide) only [callbackMemory, savedSchedule, store64, DisjointRead.read_field,
    readLE_store64, and_self]

/-- The current user goroutine saves its schedule and reaches the linked flush
callback on g0's stack. The callback receives the flush descriptor in x26,
the suspended user goroutine in x7 and the restoration PC in x1. All remaining
registers and the four writes are specified by the final state. -/
theorem reaches_callback_on_user_stack (r : Nat → Word) (m : Memory) (machine signal g0 sp : Word)
    (call : Call r m machine signal g0) (notSignal : r 27 ≠ signal) (notScheduler : r 27 ≠ g0)
    (current : readLE m (machine + 184) 8 = r 27)
    (currentSafe : Apart (frame (r 2)) (machine + 184) 8)
    (ctx : readLE m (r 27 + 80) 8 = 0)
    (frameSafe : DisjointRead (r 27) 96 (frame (r 2)) 8)
    (systemCodeSafe : DisjointRead (r 27) 96 entry image.size)
    (saveCode : Text.Mapped Save.entry Save.image m)
    (saveSafe : DisjointFromSwitch r Save.entry Save.image.size)
    (saveGCode : Text.Mapped SaveG.entry SaveG.image m)
    (saveGSafe : DisjointFromSwitch r SaveG.entry SaveG.image.size)
    (flag : m cgoFlag = 0) (flagSafe : DisjointFromSwitch r cgoFlag 1)
    (stack : readLE m (g0 + 56) 8 = sp) (stackSafe : DisjointFromSwitch r (g0 + 56) 8)
    (descriptor : readLE m WriteBarrier.Flush.callbackDescriptor 8 =
      WriteBarrier.Flush.callbackEntry)
    (descriptorSafe : DisjointFromSwitch r WriteBarrier.Flush.callbackDescriptor 8) :
    Reaches ⟨entry, r, m⟩ ⟨WriteBarrier.Flush.callbackEntry, switchedRegs
      (put (put (put r 26 WriteBarrier.Flush.callbackDescriptor) 7 (r 27)) 6 g0) sp,
      callbackMemory r m⟩ := by
  obtain ⟨⟨pc, regs, mem⟩, path, hpc, hr, hm⟩ :=
    reaches_save_on_user_stack r m machine signal g0 call notSignal notScheduler current currentSafe
  change pc = _ at hpc
  change regs = _ at hr
  change mem = _ at hm
  subst pc regs mem
  let saveRegs := put (put (dispatchRegs r machine g0) 7 (r 27)) 1 (entry + 54)
  let spilled := store64 m (frame (r 2)) (r 1)
  have keepCtx := ((frameSafe.flip.field 80 8 (by decide)).read_store m (r 1)).trans ctx
  have save := saves_schedule saveRegs spilled (saveCode.afterStore 8 (r 1) saveSafe.1)
    saveSafe.2 keepCtx (by decide : (entry + 54) &&& ~~~1 = entry + 54)
  have byte := read_callbackMemory flagSafe m
  rw [readByte, readByte, flag] at byte
  have clean : callbackMemory r m cgoFlag = 0 := by
    simpa using congrArg (BitVec.truncate 8) byte
  have jump := dispatch_after_save (put saveRegs 31 0) (callbackMemory r m) sp
    (mappedCallback call.code ⟨call.textSafe, systemCodeSafe⟩) (mappedCallback saveGCode saveGSafe)
    clean ((read_callbackMemory stackSafe m).trans stack) rfl
    ((read_callbackMemory descriptorSafe m).trans descriptor)
  have regsEq : switchedRegs (put saveRegs 31 0) sp = switchedRegs
      (put (put (put r 26 WriteBarrier.Flush.callbackDescriptor) 7 (r 27)) 6 g0) sp := by
    funext i
    simp (config := { contextual := true }) [switchedRegs, saveRegs, dispatchRegs, put_apply]
  rw [← regsEq]
  exact (path.trans save).trans jump

end BtcVerified.Impl.Btcd.RiscV.SystemStack
