import BtcVerified.Impl.Btcd.RiscV.SuccessMapCall
import BtcVerified.Impl.Btcd.RiscV.SuccessHash8Image

/-!
  # The byte hasher used by the initialized opcode map

  Go's mapaccess2 tests the map pointer, its used count and its writing flag
  before it hashes a lookup key. For the scanner's type, the function value
  in read-only memory points to runtime.memhash8.

  Checked claims:
  * On a represented nonempty map with sufficient stack and no write in
    progress, the lookup calls the linked byte hasher with the key pointer
    and the map seed. The input byte survives the four stack writes.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapLookup

set_option maxRecDepth 8192

/-- The base of the runtime mapaccess2 stack frame. -/
def frame (sp : Word) := sp + (-104)

/-- Memory after saving the return address, type, map pointer and key pointer. -/
def hashMemory (r : Nat → Word) (m : Memory) : Memory :=
  let f := frame (r 2)
  store64 (store64 (store64 (store64 m f (r 1)) (f + 112) (r 10)) (f + 120) (r 11))
    (f + 128) (r 12)

private theorem firstSlot {sp a : Word} {n : Nat} (safe : DisjointRead sp 136 a n) :
    Apart sp a n := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using safe.storeField 0 8 (by decide)

/-- Bytes outside the frame and its argument slots retain their values at the hash call. -/
theorem read_hashMemory (r : Nat → Word) (m : Memory) (a : Word) (n : Nat)
    (safe : DisjointRead (frame (r 2)) 136 a n) :
    readLE (hashMemory r m) a n = readLE m a n :=
  ((safe.storeField 128 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 120 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 112 8 (by decide)).read_store _ _).trans <|
    (firstSlot safe).read_store _ _

private theorem hashCall (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (typ : r 10 = mapType) (desc : readLE m (mapType + 72) 8 = hashDescriptor)
    (target : readLE m hashDescriptor 8 = Hash8.entry) :
    Arrives ⟨entry + 86, r, m⟩ (fun s =>
      s.pc = Hash8.entry ∧ s.regs 1 = entry + 102 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = r 12 ∧ s.regs 11 = readLE m (r 11 + 8) 8 ∧ s.regs 26 = hashDescriptor ∧
      s.regs 27 = r 27 ∧ s.mem = m) := by
  symbol_step (entry, image, mapped) 86 4 (.load 26 10 8 72)
  rw [typ, desc]
  symbol_step (entry, image, mapped) 90 4 (.load 5 26 8 0)
  rw [target]
  symbol_step (entry, image, mapped) 94 2 (.load 11 11 8 8)
  symbol_step (entry, image, mapped) 96 2 (.add 10 0 12)
  symbol_step (entry, image, mapped) 98 4 (.jalr 1 5 0)
  exact ⟨_, .refl, rfl, rfl, rfl, BitVec.zero_add _, rfl, rfl, rfl, rfl⟩

/-- On the nonempty idle map path, mapaccess2 calls the linked hasher with the
original key pointer and map seed. The call preserves the key byte, has the
closure in x26, and saves its arguments and link in the specified stack slots. -/
theorem calls_byte_hasher (r : Nat → Word) (m : Memory) (mapped : Text.Mapped entry image m)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (typ : r 10 = mapType) (nonnull : r 11 ≠ 0) (used : readLE m (r 11) 8 ≠ 0)
    (idle : readLE m (r 11 + 34) 1 = 0)
    (desc : readLE m (mapType + 72) 8 = hashDescriptor)
    (target : readLE m hashDescriptor 8 = Hash8.entry)
    (codeSafe : DisjointRead (frame (r 2)) 136 entry image.size)
    (mapSafe : DisjointRead (frame (r 2)) 136 (r 11) 35)
    (typeSafe : DisjointRead (frame (r 2)) 136 (mapType + 72) 8)
    (descSafe : DisjointRead (frame (r 2)) 136 hashDescriptor 8)
    (keySafe : DisjointRead (frame (r 2)) 136 (r 12) 1) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      s.pc = Hash8.entry ∧ s.regs 1 = entry + 102 ∧ s.regs 2 = frame (r 2) ∧
      s.regs 10 = r 12 ∧ s.regs 11 = readLE m (r 11 + 8) 8 ∧
      s.regs 26 = hashDescriptor ∧ s.regs 27 = r 27 ∧ s.mem = hashMemory r m ∧
      readLE s.mem (r 12) 1 = readLE m (r 12) 1) := by
  have saved := mapped.afterStore 8 (r 1) (firstSlot codeSafe)
  have a := saved.afterStore 8 (r 10) (codeSafe.storeField 112 8 (by decide))
  have b := a.afterStore 8 (r 11) (codeSafe.storeField 120 8 (by decide))
  have code : Text.Mapped entry image (hashMemory r m) :=
    b.afterStore 8 (r 12) (codeSafe.storeField 128 8 (by decide))
  symbol_step (entry, image, mapped) 0 4 (.load 6 27 8 16)
  symbol_step (entry, image, mapped) 4 4 (.bltu 6 2 24)
  rw [ite_eq_left (decide_eq_true room)]
  symbol_step (entry, image, mapped) 28 4 (.sd 2 1 (-104))
  symbol_step (entry, image, saved) 32 4 (.addi 2 2 (-104))
  symbol_step (entry, image, saved) 36 2 (.sd 2 1 0)
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  symbol_step (entry, image, saved) 38 4 (.beq 11 0 200)
  rw [ite_eq_right (fun h => nonnull (eq_of_beq h))]
  symbol_step (entry, image, saved) 42 4 (.load 5 11 8 0)
  have safeUsed : Apart (frame (r 2)) (r 11) 8 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (firstSlot mapSafe).field 0 8 (by decide)
  rw [safeUsed.read_store]
  symbol_step (entry, image, saved) 46 4 (.beq 5 0 192)
  rw [ite_eq_right (fun h => used (eq_of_beq h))]
  symbol_step (entry, image, saved) 50 2 (.sd 2 10 112)
  symbol_step (entry, image, a) 52 2 (.sd 2 11 120)
  symbol_step (entry, image, b) 54 2 (.sd 2 12 128)
  symbol_step (entry, image, code) 56 4 (.load 5 11 1 34)
  have idle' : readLE (hashMemory r m) (r 11 + 34) 1 = 0 :=
    (read_hashMemory r m (r 11 + 34) 1 (mapSafe.field 34 1 (by decide))).trans idle
  rw [idle']
  symbol_step (entry, image, code) 60 4 (.beq 5 0 26)
  let ready := put (put (put (put r 6 (readLE m (r 27 + 16) 8)) 2 (frame (r 2))) 5
    (readLE m (r 11) 8)) 5 0
  obtain ⟨s, path, pc, link, sp, key, seed, closure, g, mem⟩ :=
    hashCall ready _ code typ ((read_hashMemory _ _ _ _ typeSafe).trans desc)
      ((read_hashMemory _ _ _ _ descSafe).trans target)
  exact ⟨s, path, pc, link, sp, key,
    seed.trans (read_hashMemory _ _ _ _ (mapSafe.field 8 8 (by decide))),
    closure, g, mem, mem ▸ read_hashMemory _ _ _ _ keySafe⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapLookup
