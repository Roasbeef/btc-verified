import BtcVerified.Impl.Btcd.RiscV.FlushWorkOrdinary

/-!
  # Reaching the Go write-barrier buffer reset from entry

  The first processor leaf computes a word count; the second saves the working
  registers and resets the per-P buffer cursor. This theorem composes them on
  the ordinary branch, with enough separation to keep the linked text and
  P-local cursor distinct from the stack stores.

  Checked claims:
  * A computed word count of at most 512 reaches the buffer reset at +78.
  * The resulting register file, ordered stores, and zero cursor are explicit.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work

set_option maxRecDepth 8192

/-- Registers at the ordinary work-count successor, before the cursor reset. -/
def ordinaryBranchRegs (r : Nat → Word) (m : Memory) (p next : Word) : Nat → Word :=
  put (put (put (put (put (put (put (put (put r 10 p)
    6 (readLE m (r 27 + 24) 8)) 2 (frame (r 2))) 31 0x2000)
    5 (bufferStart p)) 31 (p + 0x2000)) 6 next)
    5 (wordCount p next)) 6 0x200

/-- With an ordinary word count and separated text, stack, and P cursor, the
actual processor instructions reach the cursor reset at +78. The memory is
the entry return-address spill, two later stack stores, then the P cursor
store; no subsequent shading or heap scan is included. -/
theorem reaches_cursor_reset (r : Nat → Word) (m : Memory)
    (p next probe : Word)
    (mapped : Text.Mapped entry image m)
    (room : (readLE m (r 27 + 24) 8).toNat < (r 2).toNat)
    (textFrameSafe : DisjointRead (frame (r 2)) 112 entry image.size)
    (probeValue : readLE m p 8 = probe)
    (probeSafe : Apart (frame (r 2)) p 8)
    (cursor : readLE m (nextSlot p) 8 = next)
    (cursorFrameSafe : DisjointRead (frame (r 2)) 112 (nextSlot p) 8)
    (ordinary : (wordCount p next).toNat ≤ 0x200) :
    Arrives ⟨entry, put r 10 p, m⟩ (fun s =>
      s = ⟨entry + 78,
        put (ordinaryBranchRegs r m p next) 31 (p + 0x2000),
        ordinaryPrefixMemory (ordinaryBranchRegs r m p next)
          (store64 m (frame (r 2)) (r 1)) p⟩ ∧
      readLE s.mem (nextSlot p) 8 = 0) := by
  have baseTextSafe : Apart (frame (r 2)) entry image.size := by
    intro i hi
    exact le_trans (by decide : 8 ≤ 112) (textFrameSafe i hi)
  have baseCursorSafe : Apart (frame (r 2)) (nextSlot p) 8 := by
    intro i hi
    exact le_trans (by decide : 8 ≤ 112) (cursorFrameSafe i hi)
  let q := ordinaryBranchRegs r m p next
  let m1 := store64 m (frame (r 2)) (r 1)
  have hPrefix := reaches_capacity_branch r m p next probe mapped room
    baseTextSafe probeValue probeSafe cursor baseCursorSafe
  obtain ⟨mid, path, midState, _⟩ := hPrefix
  have ordinaryBranch : ¬ (0x200 : Word).toNat < (wordCount p next).toNat :=
    Nat.not_lt.mpr ordinary
  have state : mid = ⟨entry + 66, q, m1⟩ := by
    simpa only [ite_eq_right ordinaryBranch, ordinaryBranchRegs, q, m1,
      show entry + BitVec.ofNat 64 62 + 4 = entry + 66 by decide]
      using midState
  rw [state] at path
  have q2 : q 2 = frame (r 2) := by
    simp [q, ordinaryBranchRegs, put_apply]
  have q10 : q 10 = p := by
    simp [q, ordinaryBranchRegs, put_apply]
  have mapped1 : Text.Mapped entry image m1 :=
    mapped.afterStore 8 (r 1) baseTextSafe
  have textSafe1 : DisjointRead (q 2) 112 entry image.size := by
    simpa only [q2] using textFrameSafe
  have tail := resets_buffer_cursor q m1 p mapped1 q10 textSafe1
  exact Arrives.prepend path tail

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work
