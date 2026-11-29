import BtcVerified.Impl.Btcd.RiscV.BarrierFlush
import BtcVerified.Impl.Btcd.RiscV.FlushTargets

/-!
  # A Go function value at the system-stack call

  The normal flush path computes a PC-relative pointer to a linked function
  descriptor. It passes this pointer in the outgoing ABI slot and calls
  systemstack. The callee can read the pointer and its entry word in memory.

  Checked claims:
  * A nonpositive signed dying field reaches the system-stack entry from the flush entry.
  * The four fetched instructions reach the linked system-stack entry, preserve
    the callback descriptor, and specify all registers and memory at the call.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier

/-- Full machine state and readable closure at the system-stack call boundary. -/
def SystemStackCall (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = Flush.systemStackEntry ∧
  s.regs = put (put r 5 Flush.callbackDescriptor) 1 (Flush.entry + 70) ∧
  s.mem = store64 m (r 2 + 8) Flush.callbackDescriptor ∧
  readLE s.mem (r 2 + 8) 8 = Flush.callbackDescriptor ∧
  readLE s.mem Flush.callbackDescriptor 8 = Flush.callbackEntry

/-- The normal flush branch passes the linked callback descriptor at sp + 8
and reaches the system-stack entry. Its link points to the reload at +70,
and the descriptor in the resulting memory still names the callback. -/
theorem calls_systemStack (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped Flush.entry Flush.image m)
    (textSafe : Apart (r 2 + 8) Flush.entry Flush.image.size)
    (closure : readLE m Flush.callbackDescriptor 8 = Flush.callbackEntry)
    (closureSafe : Apart (r 2 + 8) Flush.callbackDescriptor 8) :
    Arrives ⟨Flush.entry + 56, r, m⟩ (SystemStackCall r m) := by
  have code := mapped.afterStore 8 Flush.callbackDescriptor textSafe
  symbol_step (Flush.entry, Flush.image, mapped) 56 4 (.auipc 5 0x616000)
  symbol_step (Flush.entry, Flush.image, mapped) 60 4 (.addi 5 5 (-0xf0))
  symbol_step (Flush.entry, Flush.image, mapped) 64 2 (.sd 2 5 8)
  symbol_step (Flush.entry, Flush.image, code) 66 4 (.jal 1 0x34ade)
  refine ⟨_, .refl, rfl, ?_, rfl, readLE_store64 _ _ _, ?_⟩
  · funext i
    simp (config := { contextual := true }) [put, Flush.entry.eq_1, Flush.callbackDescriptor.eq_1]
  · exact (closureSafe.read_store m Flush.callbackDescriptor).trans closure

/-- Starting at the flush entry with a nonpositive dying field reaches the linked
system-stack call. The prologue and the outgoing argument account for the
entire 16-byte frame, with the callback still readable at the callee. -/
theorem reaches_systemStack_of_nonpositive (r : Nat → Word) (m : Memory) (machine : Word)
    (dying : BitVec 32) (normal : dying.toInt ≤ 0)
    (mapped : Text.Mapped Flush.entry Flush.image m)
    (textSafe : DisjointRead (flushFrame (r 2)) 16 Flush.entry Flush.image.size)
    (g : readLE m (r 27 + 48) 8 = machine)
    (gSafe : Apart (flushFrame (r 2)) (r 27 + 48) 8)
    (field : (readLE m (machine + 268) 4).truncate 32 = dying)
    (fieldSafe : Apart (flushFrame (r 2)) (machine + 268) 4)
    (closure : readLE m Flush.callbackDescriptor 8 = Flush.callbackEntry)
    (closureSafe : DisjointRead (flushFrame (r 2)) 16 Flush.callbackDescriptor 8) :
    Arrives ⟨Flush.entry, r, m⟩ (SystemStackCall
      (put (put (put r 2 (flushFrame (r 2))) 5 machine) 6 (dying.signExtend 64))
      (store64 m (flushFrame (r 2)) (r 1))) := by
  have first {a : Word} {n : Nat} (safe : DisjointRead (flushFrame (r 2)) 16 a n) :
      Apart (flushFrame (r 2)) a n := fun j hj => le_trans (by decide : 8 ≤ 16) (safe j hj)
  have branch := selects_flush_path r m machine dying mapped (first textSafe) g gSafe
    field fieldSafe
  rw [ite_eq_left normal] at branch
  apply Arrives.prepend branch
  apply calls_systemStack _ _ (mapped.afterStore 8 _ (first textSafe))
  · simpa (config := { decide := true }) only [put_apply, ↓reduceIte] using!
      textSafe.storeField 8 8 (by decide)
  · exact ((first closureSafe).read_store m (r 1)).trans closure
  · simpa (config := { decide := true }) only [put_apply, ↓reduceIte] using!
      closureSafe.storeField 8 8 (by decide)

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier
