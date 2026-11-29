import BtcVerified.Impl.Btcd.RiscV.WriteBarrier
import BtcVerified.Impl.Btcd.RiscV.BarrierFlushImage
import BtcVerified.Impl.Btcd.RiscV.BarrierFlushThunkImage

/-!
  # Calling the Go write-barrier flush

  The short-buffer branch saves 23 integer registers in the existing 216-byte
  frame and calls a tail-jump thunk. Every compressed store is decoded from
  its own PC and checked against the register and offset at that position.

  Checked claims:
  * The short-buffer block reaches the linked flush routine, sets its return PC
    to the reload sequence, and changes memory only through the 23 spills.
  * From the reservation entry, a 24-byte request whose candidate cursor exceeds
    the buffer limit reaches that routine with all stack writes accounted for.
  * The flush prologue reads the signed 32-bit dying field through g.m. A
    positive value selects the discard path. All other values select the code
    that calls systemstack.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier

set_option maxRecDepth 8192

/-- Register saved by the compressed store at index i of the flush spill sequence. -/
def spillReg (i : Nat) : Nat := if i < 5 then i + 5 else if i < 20 then i + 7 else i + 8

/-- Memory after the first n register spills of the short-buffer block. -/
def flushSpills (r : Nat → Word) (m : Memory) : Nat → Memory
  | 0 => m
  | i + 1 => store64 (flushSpills r m i) (r 2 + BitVec.ofNat 64 (8 * (i + 1))) (r (spillReg i))

private theorem mappedSpills {a : Word} {bytes : Array (BitVec 8)} {m : Memory}
    (r : Nat → Word) (mapped : Text.Mapped a bytes m)
    (safe : DisjointRead (r 2) 216 a bytes.size) (n : Nat) (bound : n ≤ 23) :
    Text.Mapped a bytes (flushSpills r m n) := by
  induction n with
  | zero => exact mapped
  | succ i ih => exact (ih (by omega)).afterStore 8 _ (safe.storeField _ _ (by omega))

private theorem spillSteps (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped Reserve.entry Reserve.image m)
    (safe : DisjointRead (r 2) 216 Reserve.entry Reserve.image.size) (n : Nat) (bound : n ≤ 23) :
    Reaches ⟨Reserve.entry + 68, r, m⟩
      ⟨Reserve.entry + BitVec.ofNat 64 (68 + 2 * n), r, flushSpills r m n⟩ := by
  let parcel (i : Nat) := (readLE (Text.text Reserve.entry Reserve.image)
    (Reserve.entry + BitVec.ofNat 64 (68 + 2 * i)) 2).toNat
  have decoded : ∀ i : Fin 23, parcel i % 4 ≠ 3 ∧
      decode16 (parcel i) = some (.sd 2 (spillReg i) (BitVec.ofNat 64 (8 * (i.val + 1)))) ∧
      spillReg i ≠ 0 := by decide +kernel
  induction n with
  | zero => exact .refl
  | succ i ih =>
    obtain ⟨short, op, nonzero⟩ := decoded ⟨i, by omega⟩
    have size : Reserve.image.size = 168 := by decide
    have stepOp := Text.decodedStep (entry := Reserve.entry) (image := Reserve.image)
      (by decide) (68 + 2 * i) 2 (.sd 2 (spillReg i) (BitVec.ofNat 64 (8 * (i + 1))))
      (by omega) (by decide) (ite_eq_right short) op r _ (mappedSpills r mapped safe i (by omega))
    apply (ih (by omega)).tail
    have pc : Reserve.entry + BitVec.ofNat 64 (68 + 2 * i) + BitVec.ofNat 64 2 =
        Reserve.entry + BitVec.ofNat 64 (68 + 2 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    simpa (config := { decide := true }) only [execute, reg, ite_eq_right nonzero, pc, flushSpills,
      ↓reduceIte] using stepOp

/-- The short-buffer spill block calls the flush function through its linked ABI
thunk. Its return address points at the first reload. It preserves every other
register and writes exactly the 23 specified words in its frame. -/
theorem calls_flush (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped Reserve.entry Reserve.image m)
    (safe : DisjointRead (r 2) 216 Reserve.entry Reserve.image.size)
    (thunk : Text.Mapped FlushThunk.entry FlushThunk.image m)
    (thunkSafe : DisjointRead (r 2) 216 FlushThunk.entry FlushThunk.image.size) :
    Arrives ⟨Reserve.entry + 68, r, m⟩ (fun s => s.pc = Flush.entry ∧
      s.mem = flushSpills r m 23 ∧ s.regs = put r 1 (Reserve.entry + 118)) := by
  apply Arrives.prepend (spillSteps r m mapped safe 23 (by decide))
  have code := mappedSpills r mapped safe 23 (by decide)
  have abi := mappedSpills r thunk thunkSafe 23 (by decide)
  symbol_step (Reserve.entry, Reserve.image, code) 114 4 (.jal 1 0x285e)
  change Arrives ⟨FlushThunk.entry, _, _⟩ _
  symbol_step (FlushThunk.entry, FlushThunk.image, abi) 0 4 (.jal 0 (-0x37268))
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- From the reservation entry, a three-word request whose computed cursor exceeds
the unsigned limit takes the short-buffer branch and calls the linked flush routine.
Its return address points to the reload block. Memory contains the entry spills
and the 23 additional words saved from the registers at the capacity test. -/
theorem reaches_flush_of_short (r : Nat → Word) (m : Memory) (machine p start limit : Word)
    (mapped : Text.Mapped Reserve.entry Reserve.image m)
    (textSafe : DisjointRead (frame (r 2)) 216 Reserve.entry Reserve.image.size)
    (thunk : Text.Mapped FlushThunk.entry FlushThunk.image m)
    (thunkSafe : DisjointRead (frame (r 2)) 216 FlushThunk.entry FlushThunk.image.size)
    (g : readLE m (r 27 + 48) 8 = machine)
    (gSafe : DisjointRead (frame (r 2)) 216 (r 27 + 48) 8)
    (proc : readLE m (machine + 208) 8 = p)
    (procSafe : DisjointRead (frame (r 2)) 216 (machine + 208) 8)
    (next : readLE m (nextSlot p) 8 = start)
    (nextSafe : DisjointRead (frame (r 2)) 216 (nextSlot p) 8)
    (ending : readLE m (endSlot p) 8 = limit)
    (endSafe : DisjointRead (frame (r 2)) 216 (endSlot p) 8)
    (request : r 24 = 24) (short : limit.toNat < (start + 24).toNat) :
    Arrives ⟨Reserve.entry, r, m⟩ (fun s => s.pc = Flush.entry ∧
      s.mem = flushSpills (capacityRegs r p start limit) (saved r m) 23 ∧
      s.regs = put (capacityRegs r p start limit) 1 (Reserve.entry + 118)) := by
  apply Arrives.prepend (reaches_capacity r m machine p start limit mapped textSafe g gSafe
    proc procSafe next nextSafe ending endSafe request)
  have code := mappedSaved r mapped textSafe
  symbol_step (Reserve.entry, Reserve.image, code) 38 4 (.bltu 31 11 30)
  have take : (capacityRegs r p start limit 31).toNat < (capacityRegs r p start limit 11).toNat :=
    short
  rw [ite_eq_left (decide_eq_true take)]
  exact calls_flush _ _ code textSafe (mappedSaved r thunk thunkSafe) thunkSafe

/-- Address at which the flush prologue saves its return PC. -/
def flushFrame (sp : Word) : Word := sp + (-16)

/-- The flush prologue saves its return address, loads g.m and its signed
32-bit dying field, and reaches the discard path at +22 for a positive value
or the system-stack path at +56 for a nonpositive value. -/
theorem selects_flush_path (r : Nat → Word) (m : Memory) (machine : Word) (dying : BitVec 32)
    (mapped : Text.Mapped Flush.entry Flush.image m)
    (textSafe : Apart (flushFrame (r 2)) Flush.entry Flush.image.size)
    (g : readLE m (r 27 + 48) 8 = machine)
    (gSafe : Apart (flushFrame (r 2)) (r 27 + 48) 8)
    (field : (readLE m (machine + 268) 4).truncate 32 = dying)
    (fieldSafe : Apart (flushFrame (r 2)) (machine + 268) 4) :
    Reaches ⟨Flush.entry, r, m⟩
      ⟨if dying.toInt ≤ 0 then Flush.entry + 56 else Flush.entry + 22,
       put (put (put r 2 (flushFrame (r 2))) 5 machine) 6 (dying.signExtend 64),
       store64 m (flushFrame (r 2)) (r 1)⟩ := by
  suffices arrived : Arrives ⟨Flush.entry, r, m⟩ (fun s => s =
      ⟨if dying.toInt ≤ 0 then Flush.entry + 56 else Flush.entry + 22,
       put (put (put r 2 (flushFrame (r 2))) 5 machine) 6 (dying.signExtend 64),
       store64 m (flushFrame (r 2)) (r 1)⟩) by
    obtain ⟨_, path, rfl⟩ := arrived
    exact path
  have code := mapped.afterStore 8 (r 1) textSafe
  have loadMachine := (gSafe.read_store m (r 1)).trans g
  symbol_step (Flush.entry, Flush.image, mapped) 0 4 (.sd 2 1 (-16))
  symbol_step (Flush.entry, Flush.image, code) 4 2 (.addi 2 2 (-16))
  symbol_step (Flush.entry, Flush.image, code) 6 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (flushFrame (r 2)) (r 1)) (flushFrame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (Flush.entry, Flush.image, code) 8 2 (.add 5 0 27)
  rw [show (0 : Word) + r 27 = r 27 from BitVec.zero_add _]
  symbol_step (Flush.entry, Flush.image, code) 10 4 (.load 5 5 8 48)
  rw [loadMachine]
  symbol_step (Flush.entry, Flush.image, code) 14 4 (.lw 6 5 268)
  rw [fieldSafe.read_store m (r 1), field]
  symbol_step (Flush.entry, Flush.image, code) 18 4 (.bge 0 6 38)
  simp only [decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { contextual := true }) [flushFrame, put]

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier
