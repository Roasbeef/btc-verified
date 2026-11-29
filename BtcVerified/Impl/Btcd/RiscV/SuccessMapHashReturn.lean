import BtcVerified.Impl.Btcd.RiscV.SuccessMapHash
import BtcVerified.Impl.Btcd.RiscV.SuccessHash8

/-!
  # Returning the hashed opcode to the map lookup

  The lookup follows the function value in the scanner's map type, runs the
  complete byte hash, and resumes at the first table-selection instruction.

  Checked claims:
  * A nonempty idle map with the scanner's type computes the hash of the
    entry byte using its live seed and process key. The trace reaches
    mapaccess2 +102 with the exact five stack slots written so far.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapLookup

set_option maxRecDepth 8192

/-- The read lies outside the two hash and lookup frames and their argument
slots, from the lowest saved link through lookup entry sp + 31. -/
def OutsideHashFrames (sp a : Word) (n : Nat) : Prop :=
  DisjointRead (Hash8.frame (frame sp)) 168 a n

private theorem lookupSafe {sp a : Word} {n : Nat} (h : OutsideHashFrames sp a n) :
    DisjointRead (frame sp) 136 a n := by
  simpa [Hash8.frame, BitVec.add_assoc] using h.storeField 32 136 (by decide)

private theorem hashSafe {sp a : Word} {n : Nat} (h : OutsideHashFrames sp a n) :
    Apart (Hash8.frame (frame sp)) a n := fun i hi => le_trans (by decide) (h i hi)

private theorem mappedAfter {a : Word} {img : Array (BitVec 8)} {m : Memory} {r : Nat → Word}
    (mapped : Text.Mapped a img m) (safe : OutsideHashFrames (r 2) a img.size) :
    Text.Mapped a img (hashMemory r m) := by
  intro i hi
  have h := read_hashMemory r m _ 1 ((lookupSafe safe).field i 1 (by omega))
  rw [readByte, readByte] at h
  have byte := congrArg (BitVec.truncate 8) h
  exact (by simpa using byte : hashMemory r m (a + BitVec.ofNat 64 i) =
    m (a + BitVec.ofNat 64 i)).trans (mapped i hi)

/-- From mapaccess2 entry the runtime obtains the hash of the original key
byte, map seed and process key words, then resumes lookup at +102. The final
memory consists of the four lookup spills and the hash wrapper's saved link. -/
theorem hashes_opcode_before_probe (r : Nat → Word) (m : Memory)
    (lookup : Text.Mapped entry image m ∧ OutsideHashFrames (r 2) entry image.size)
    (wrapper : Text.Mapped Hash8.entry Hash8.image m ∧
      OutsideHashFrames (r 2) Hash8.entry Hash8.image.size)
    (thunk : Text.Mapped HashThunk.entry HashThunk.image m ∧
      OutsideHashFrames (r 2) HashThunk.entry HashThunk.image.size)
    (fallback : Text.Mapped ByteHash.entry ByteHash.image m ∧
      OutsideHashFrames (r 2) ByteHash.entry ByteHash.image.size)
    (room : (readLE m (r 27 + 16) 8).toNat + 104 < (r 2).toNat)
    (guardSafe : OutsideHashFrames (r 2) (r 27 + 16) 8)
    (typ : r 10 = mapType) (nonnull : r 11 ≠ 0) (used : readLE m (r 11) 8 ≠ 0)
    (idle : readLE m (r 11 + 34) 1 = 0)
    (mapSafe : OutsideHashFrames (r 2) (r 11) 35)
    (desc : readLE m (mapType + 72) 8 = hashDescriptor)
    (typeSafe : OutsideHashFrames (r 2) (mapType + 72) 8)
    (target : readLE m hashDescriptor 8 = Hash8.entry)
    (descSafe : OutsideHashFrames (r 2) hashDescriptor 8)
    (byteSafe : OutsideHashFrames (r 2) (r 12) 1) (keysSafe : OutsideHashFrames (r 2) hashKey 16)
    (constant : readLE m hashConstantAddr 8 = hashConstant)
    (constantSafe : OutsideHashFrames (r 2) hashConstantAddr 8) :
    Arrives ⟨entry, r, m⟩ (fun s =>
      s.pc = entry + 102 ∧ s.regs 1 = entry + 102 ∧ s.regs 2 = frame (r 2) ∧ s.regs 27 = r 27 ∧
      s.regs 10 = ByteHash.hash (m (r 12)) (readLE m (r 11 + 8) 8)
        (readLE m hashKey 8) (readLE m (hashKey + 8) 8) ∧
      s.mem = store64 (hashMemory r m) (Hash8.frame (frame (r 2))) (entry + 102)) := by
  obtain ⟨⟨pc, regs, mem⟩, path, pcEq, link, stack, key, seed, _, g, memEq, byte⟩ :=
    calls_byte_hasher r m lookup.1 (by omega) typ nonnull used idle desc target
      (lookupSafe lookup.2) (lookupSafe mapSafe) (lookupSafe typeSafe) (lookupSafe descSafe)
      (lookupSafe byteSafe)
  change pc = _ at pcEq
  change mem = _ at memEq
  subst pc mem
  change regs 1 = entry + 102 at link
  change regs 2 = frame (r 2) at stack
  change regs 10 = r 12 at key
  change regs 11 = readLE m (r 11 + 8) 8 at seed
  change regs 27 = r 27 at g
  apply Arrives.prepend path
  have enough : (readLE (hashMemory r m) (regs 27 + 16) 8).toNat < (regs 2).toNat := by
    rw [g, stack, read_hashMemory _ _ _ _ (lookupSafe guardSafe), frame, BitVec.add_neg_eq_sub,
      BitVec.toNat_sub_of_le (show (104 : Word) ≤ r 2 from (by change 104 ≤ (r 2).toNat; omega))]
    change _ < (r 2).toNat - 104
    omega
  have savedByte : hashMemory r m (r 12) = m (r 12) := by
    change readLE (hashMemory r m) (r 12) 1 = readLE m (r 12) 1 at byte
    rw [readByte, readByte] at byte
    simpa using congrArg (BitVec.truncate 8) byte
  obtain ⟨before, after, steps, _, ret, p, l, sp, goroutine, result, writes, _⟩ :=
    Hash8.returns_hash regs _ (mappedAfter wrapper.1 wrapper.2) (mappedAfter thunk.1 thunk.2)
      (mappedAfter fallback.1 fallback.2) enough (stack ▸ hashSafe wrapper.2)
      (stack ▸ hashSafe thunk.2) (stack ▸ hashSafe fallback.2)
      (stack ▸ key ▸ hashSafe byteSafe) (stack ▸ hashSafe keysSafe) (stack ▸ hashSafe constantSafe)
      ((read_hashMemory _ _ _ _ (lookupSafe constantSafe)).trans constant) (by rw [link]; decide)
  refine ⟨after, steps.tail ret, p.trans link, l.trans link, sp.trans stack,
    goroutine.trans g, ?_, by rw [writes, stack, link]⟩
  rw [result, key, savedByte, seed]
  have salt₀ : DisjointRead (frame (r 2)) 136 hashKey 8 :=
    fun i hi => lookupSafe keysSafe i (by omega)
  have salt₁ : DisjointRead (frame (r 2)) 136 (hashKey + 8) 8 :=
    (lookupSafe keysSafe).field 8 8 (by decide)
  rw [read_hashMemory _ _ _ _ salt₀, read_hashMemory _ _ _ _ salt₁]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapLookup
