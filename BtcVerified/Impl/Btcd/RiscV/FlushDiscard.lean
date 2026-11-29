import BtcVerified.Impl.Btcd.RiscV.BarrierFlush

/-!
  # Discarding the Go write-barrier buffer

  When m.dying is positive, runtime.wbBufFlush loads the current P and resets
  its write-barrier cursor to the start of the inline buffer. The load into x0
  at +26 is Go's nil check. Data memory in this machine model is total.

  Checked claims:
  * Starting at the flush entry, the discard path retires the linked RET. It
    restores the stack pointer and return address, resets next to the first
    buffer entry and preserves end. The only writes are the return-address
    spill and the cursor store.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier

set_option maxRecDepth 8192

/-- Address of the first pointer slot in the Go P's inline write-barrier buffer. -/
def bufferStart (p : Word) : Word := p + 0x2560

/-- On return from the discard path the cursor points at the first buffer slot,
the end field is unchanged, and every register except x5, x6 and x31 retains
its entry value. Memory differs only by the return-address spill and cursor store. -/
def Discarded (r : Nat → Word) (m : Memory) (p : Word) (s : State) : Prop :=
  s.pc = r 1 ∧
  s.regs = put (put (put r 5 p) 6 (bufferStart p)) 31 (0x2000 + p) ∧
  s.mem = store64 (store64 m (flushFrame (r 2)) (r 1)) (nextSlot p) (bufferStart p) ∧
  readLE s.mem (nextSlot p) 8 = bufferStart p ∧
  readLE s.mem (endSlot p) 8 = readLE m (endSlot p) 8

/-- From the state established by the flush prologue at +22, the linked discard
block resets the current P's cursor and returns to the saved aligned PC. -/
theorem returns_discard_block (r : Nat → Word) (m : Memory) (machine p : Word) (dying : BitVec 32)
    (mapped : Text.Mapped Flush.entry Flush.image m)
    (textSafe : Apart (flushFrame (r 2)) Flush.entry Flush.image.size)
    (cursorCode : Apart (nextSlot p) Flush.entry Flush.image.size)
    (proc : readLE m (machine + 208) 8 = p)
    (procSafe : Apart (flushFrame (r 2)) (machine + 208) 8)
    (nextSafe : Apart (flushFrame (r 2)) (nextSlot p) 8)
    (endSafe : Apart (flushFrame (r 2)) (endSlot p) 8)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨Flush.entry + 22,
      put (put (put r 2 (flushFrame (r 2))) 5 machine) 6 (dying.signExtend 64),
      store64 m (flushFrame (r 2)) (r 1)⟩ (Discarded r m p) := by
  let saved := store64 m (flushFrame (r 2)) (r 1)
  let out := store64 saved (nextSlot p) (bufferStart p)
  have code : Text.Mapped Flush.entry Flush.image saved := mapped.afterStore 8 (r 1) textSafe
  have codeOut : Text.Mapped Flush.entry Flush.image out :=
    code.afterStore 8 (bufferStart p) cursorCode
  have loadP := (procSafe.read_store m (r 1)).trans proc
  have loadRA : readLE out (flushFrame (r 2)) 8 = r 1 :=
    (nextSafe.flip.read_store _ _).trans (readLE_store64 _ _ _)
  symbol_step (Flush.entry, Flush.image, code) 22 4 (.load 5 5 8 208)
  rw [loadP]
  symbol_step (Flush.entry, Flush.image, code) 26 4 (.lb 0 5 0)
  rw [show ∀ (regs : Nat → Word) (v : Word), put regs 0 v = regs from fun _ _ => rfl]
  symbol_step (Flush.entry, Flush.image, code) 30 2 (.lui 31 0x2000)
  symbol_step (Flush.entry, Flush.image, code) 32 4 (.addiw 31 31 0x560)
  symbol_step (Flush.entry, Flush.image, code) 36 4 (.add 6 5 31)
  symbol_step (Flush.entry, Flush.image, code) 40 2 (.lui 31 0x2000)
  symbol_step (Flush.entry, Flush.image, code) 42 2 (.add 31 31 5)
  symbol_step (Flush.entry, Flush.image, code) 44 4 (.sd 31 6 0x550)
  change Finishes ⟨_, _, out⟩ _
  symbol_step (Flush.entry, Flush.image, codeOut) 48 2 (.load 1 2 8 0)
  rw [loadRA]
  symbol_step (Flush.entry, Flush.image, codeOut) 50 2 (.addi 2 2 16)
  rw [show flushFrame (r 2) + 16 = r 2 by
    unfold flushFrame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _]
  apply retireReturn (Text.decodedStep (entry := Flush.entry) (image := Flush.image) (by decide)
    52 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ codeOut)
    ((Text.readText (by decide) codeOut 52 4 (by decide)).trans (by decide))
  refine ⟨by simpa [execute, reg, put] using aligned, ?_, rfl, readLE_store64 _ _ _, ?_⟩
  · funext i
    simp (config := { contextual := true }) [execute, bufferStart, put]
    grind only
  · exact (DisjointRead.read_field saved (0x2000 + p) 0x550 0x558 _ 8 8 (by decide)).trans
      (endSafe.read_store _ _)

/-- If g.m.dying is positive, the linked flush returns to its aligned caller
with the cursor reset to the first buffer slot and the end unchanged. The
return restores the caller's stack and all registers apart from x5, x6 and x31. -/
theorem returns_flush_of_dying (r : Nat → Word) (m : Memory) (machine p : Word) (dying : BitVec 32)
    (mapped : Text.Mapped Flush.entry Flush.image m)
    (textSafe : Apart (flushFrame (r 2)) Flush.entry Flush.image.size)
    (cursorCode : Apart (nextSlot p) Flush.entry Flush.image.size)
    (g : readLE m (r 27 + 48) 8 = machine)
    (gSafe : Apart (flushFrame (r 2)) (r 27 + 48) 8)
    (field : (readLE m (machine + 268) 4).truncate 32 = dying)
    (fieldSafe : Apart (flushFrame (r 2)) (machine + 268) 4)
    (positive : 0 < dying.toInt)
    (proc : readLE m (machine + 208) 8 = p)
    (procSafe : Apart (flushFrame (r 2)) (machine + 208) 8)
    (nextSafe : Apart (flushFrame (r 2)) (nextSlot p) 8)
    (endSafe : Apart (flushFrame (r 2)) (endSlot p) 8)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨Flush.entry, r, m⟩ (Discarded r m p) := by
  have prefixSteps := selects_flush_path r m machine dying mapped textSafe g gSafe field fieldSafe
  rw [ite_eq_right (by omega)] at prefixSteps
  exact Finishes.prepend prefixSteps (returns_discard_block r m machine p dying mapped textSafe
    cursorCode proc procSafe nextSafe endSafe aligned)

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier
