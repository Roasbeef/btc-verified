import BtcVerified.Impl.Btcd.RiscV.SuccessHash8
import BtcVerified.Impl.Btcd.RiscV.SuccessMapAssignImage

/-!
  # Hashing an initializer key in the linked insertion routine

  The initializer passes the address of a byte in its read-only literal to
  runtime.mapassign. The routine checks the stack guard and the map's writing
  byte, saves its arguments, and calls the hash function in the map type.

  Checked claims:
  * The linked entry reaches the hash-descriptor load on an idle nonnil map,
    including a map whose used count is still zero.
  * The proof accounts for the four spills before the descriptor load.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash

set_option maxRecDepth 8192

/-- Base of the insertion routine's 168-byte stack frame. -/
def frame (sp : Word) : Word := sp + (-168)

/-- The prologue saves the caller link, type, map and key pointer. -/
def saved (r : Nat → Word) (m : Memory) : Memory :=
  let sp := frame (r 2)
  store64 (store64 (store64 (store64 m sp (r 1)) (sp + 176) (r 10)) (sp + 184) (r 11))
    (sp + 192) (r 12)

/-- A read outside both frames and the caller argument slots written by the insertion. -/
def Outside (sp a : Word) (n : Nat) : Prop := DisjointRead (Hash8.frame (frame sp)) 232 a n

private theorem parent {sp a : Word} {n : Nat} (h : Outside sp a n) :
    DisjointRead (frame sp) 200 a n := by
  simpa [Hash8.frame, BitVec.add_assoc] using h.storeField 32 200 (by decide)

private theorem child {sp a : Word} {n : Nat} (h : Outside sp a n) :
    Apart (Hash8.frame (frame sp)) a n := fun i hi => le_trans (by decide) (h i hi)

private theorem baseSafe {sp a : Word} {n : Nat} (h : DisjointRead sp 200 a n) : Apart sp a n :=
  fun i hi => le_trans (by decide) (h i hi)

/-- Each read outside the two frames retains its entry value after the four spills. -/
theorem read_saved (r : Nat → Word) (m : Memory) (a : Word) (n : Nat) (h : Outside (r 2) a n) :
    readLE (saved r m) a n = readLE m a n :=
  (((parent h).storeField 192 8 (by decide)).read_store _ _).trans <|
    (((parent h).storeField 184 8 (by decide)).read_store _ _).trans <|
      (((parent h).storeField 176 8 (by decide)).read_store _ _).trans <|
        (baseSafe (parent h)).read_store _ _

private theorem savedCode {addr : Word} {bytes : Array (BitVec 8)} (r : Nat → Word) (m : Memory)
    (code : Text.Mapped addr bytes m) (away : Outside (r 2) addr bytes.size) :
    Text.Mapped addr bytes (saved r m) := by
  have h := parent away
  exact (((code.afterStore 8 (r 1) (baseSafe h)).afterStore 8 (r 10)
    (h.storeField 176 8 (by decide))).afterStore 8 (r 11)
    (h.storeField 184 8 (by decide))).afterStore 8 (r 12) (h.storeField 192 8 (by decide))

private theorem stackRoom {guard sp : Word} (room : guard.toNat + 168 < sp.toNat)
    (n : Nat) (fits : n ≤ 168) : guard.toNat < (sp - BitVec.ofNat 64 n).toNat := by
  have small : n < 2^64 := by omega
  have repr : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt small
  have le : BitVec.ofNat 64 n ≤ sp := by change (BitVec.ofNat 64 n).toNat ≤ _; omega
  rw [BitVec.toNat_sub_of_le le, repr]
  omega

/-- On a nonnil idle map the linked assignment reaches the hash-descriptor load
with its original type, map and key registers. The goroutine survives four spills. -/
theorem reaches_hash_descriptor (r : Nat → Word) (m : Memory)
    (code : Text.Mapped MapAssign.entry MapAssign.image m)
    (codeSafe : Outside (r 2) MapAssign.entry MapAssign.image.size)
    (room : (readLE m (r 27 + 16) 8).toNat + 168 < (r 2).toNat)
    (live : r 11 ≠ 0) (idle : readLE m (r 11 + 34) 1 = 0)
    (mapSafe : Outside (r 2) (r 11) 35) :
    Arrives ⟨MapAssign.entry, r, m⟩ (fun s => s.pc = MapAssign.entry + 80 ∧
      s.regs 2 = frame (r 2) ∧ s.regs 10 = r 10 ∧ s.regs 11 = r 11 ∧
      s.regs 12 = r 12 ∧ s.regs 27 = r 27 ∧ s.mem = saved r m) := by
  let sp := frame (r 2)
  have away := parent codeSafe
  have c1 := code.afterStore 8 (r 1) (baseSafe away)
  have c2 := c1.afterStore 8 (r 10) (away.storeField 176 8 (by decide))
  have c3 := c2.afterStore 8 (r 11) (away.storeField 184 8 (by decide))
  have c4 := savedCode r m code codeSafe
  symbol_step (MapAssign.entry, MapAssign.image, code) 0 4 (.load 6 27 8 16)
  symbol_step (MapAssign.entry, MapAssign.image, code) 4 4 (.addi 7 2 (-40))
  symbol_step (MapAssign.entry, MapAssign.image, code) 8 4 (.bltu 6 7 24)
  have enough := stackRoom room 40 (by decide)
  rw [BitVec.add_neg_eq_sub]
  erw [if_pos (decide_eq_true enough)]
  symbol_step (MapAssign.entry, MapAssign.image, code) 32 4 (.sd 2 1 (-168))
  symbol_step (MapAssign.entry, MapAssign.image, c1) 36 4 (.addi 2 2 (-168))
  symbol_step (MapAssign.entry, MapAssign.image, c1) 40 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m sp (r 1)) sp (r 1)⟩ _
  rw [store64_twice]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 42 4 (.beq 11 0 0x452)
  rw [if_neg (fun h => live (eq_of_beq h))]
  symbol_step (MapAssign.entry, MapAssign.image, c1) 46 2 (.sd 2 10 176)
  symbol_step (MapAssign.entry, MapAssign.image, c2) 48 2 (.sd 2 11 184)
  symbol_step (MapAssign.entry, MapAssign.image, c3) 50 2 (.sd 2 12 192)
  symbol_step (MapAssign.entry, MapAssign.image, c4) 52 4 (.load 5 11 1 34)
  symbol_step (MapAssign.entry, MapAssign.image, c4) 56 4 (.beq 5 0 24)
  have flag := (read_saved r m _ _ (mapSafe.field 34 1 (by decide))).trans idle
  erw [if_pos (beq_iff_eq.mpr flag)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash
