import BtcVerified.Impl.Btcd.RiscV.SuccessAssignHash

/-!
  # Returning an initializer hash to the linked insertion routine

  The insertion follows the hash function stored in the scanner map type,
  runs the complete one-byte hash, and resumes at runtime.mapassign +96.

  Checked claims:
  * An idle nonnil scanner map, including one with zero used entries, hashes
    the input byte with the live map seed and process key words.
  * The hasher returns to the linked insertion with the caller frame and saved
    arguments intact and with only the two modeled link spills in memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash

set_option maxRecDepth 8192

private theorem childSafe {sp a : Word} {n : Nat} (h : Outside sp a n) :
    Apart (Hash8.frame (frame sp)) a n :=
  fun i hi => le_trans (by decide) (h i hi)

private theorem mappedAfterSaved {a : Word} {img : Array (BitVec 8)} {m : Memory}
    {r : Nat → Word} (mapped : Text.Mapped a img m) (safe : Outside (r 2) a img.size) :
    Text.Mapped a img (saved r m) := by
  intro i hi
  have h := read_saved r m _ 1 (safe.field i 1 (by omega))
  rw [readByte, readByte] at h
  have byte := congrArg (BitVec.truncate 8) h
  exact (by simpa using byte : saved r m (a + BitVec.ofNat 64 i) =
    m (a + BitVec.ofNat 64 i)).trans (mapped i hi)

/-- From runtime.mapassign entry, an idle nonnil scanner map hashes the input
byte with its live seed and process key, then returns to mapassign +96. The
claim includes a map whose used count is zero because no used-count premise is
required. The final memory contains the insertion spills and the hash wrapper's
saved link. -/
theorem hashes_key_before_insert (r : Nat → Word) (m : Memory)
    (assign : Text.Mapped MapAssign.entry MapAssign.image m ∧
      Outside (r 2) MapAssign.entry MapAssign.image.size)
    (wrapper : Text.Mapped Hash8.entry Hash8.image m ∧
      Outside (r 2) Hash8.entry Hash8.image.size)
    (thunk : Text.Mapped HashThunk.entry HashThunk.image m ∧
      Outside (r 2) HashThunk.entry HashThunk.image.size)
    (fallback : Text.Mapped ByteHash.entry ByteHash.image m ∧
      Outside (r 2) ByteHash.entry ByteHash.image.size)
    (room : (readLE m (r 27 + 16) 8).toNat + 168 < (r 2).toNat)
    (guardSafe : Outside (r 2) (r 27 + 16) 8)
    (live : r 11 ≠ 0) (idle : readLE m (r 11 + 34) 1 = 0)
    (mapSafe : Outside (r 2) (r 11) 35)
    (typ : r 10 = mapType)
    (desc : readLE m (mapType + 72) 8 = hashDescriptor)
    (typeSafe : Outside (r 2) (mapType + 72) 8)
    (target : readLE m hashDescriptor 8 = Hash8.entry)
    (descSafe : Outside (r 2) hashDescriptor 8)
    (byteSafe : Outside (r 2) (r 12) 1)
    (keysSafe : Outside (r 2) hashKey 16)
    (constant : readLE m hashConstantAddr 8 = hashConstant)
    (constantSafe : Outside (r 2) hashConstantAddr 8) :
    Arrives ⟨MapAssign.entry, r, m⟩ (fun s =>
      s.pc = MapAssign.entry + 96 ∧ s.regs 1 = MapAssign.entry + 96 ∧
      s.regs 2 = frame (r 2) ∧ s.regs 27 = r 27 ∧
      s.regs 10 = ByteHash.hash (m (r 12)) (readLE m (r 11 + 8) 8)
        (readLE m hashKey 8) (readLE m (hashKey + 8) 8) ∧
      s.mem = store64 (saved r m) (Hash8.frame (frame (r 2)))
        (MapAssign.entry + 96)) := by
  obtain ⟨⟨pc, regs, mem⟩, path, pcEq, link, stack, key, seed, goroutine, memEq⟩ :=
    calls_hasher r m assign.1 assign.2 room live idle mapSafe typ desc typeSafe target descSafe
  dsimp only at pcEq link stack key seed goroutine memEq
  subst pc mem
  apply Arrives.prepend path
  have enough : (readLE (saved r m) (regs 27 + 16) 8).toNat < (regs 2).toNat := by
    have stackLarge : (168 : Word) ≤ r 2 := by
      change 168 ≤ (r 2).toNat
      omega
    have guardBelow : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat - 168 := by
      omega
    rw [goroutine, stack, read_saved r m _ _ guardSafe, frame, BitVec.add_neg_eq_sub,
      BitVec.toNat_sub_of_le stackLarge]
    exact guardBelow
  obtain ⟨before, after, steps, _, ret, p, l, sp, g, result, writes, _⟩ :=
    Hash8.returns_hash regs (saved r m)
      (mappedAfterSaved wrapper.1 wrapper.2) (mappedAfterSaved thunk.1 thunk.2)
      (mappedAfterSaved fallback.1 fallback.2) enough
      (stack ▸ childSafe wrapper.2) (stack ▸ childSafe thunk.2)
      (stack ▸ childSafe fallback.2) (stack ▸ key ▸ childSafe byteSafe)
      (stack ▸ childSafe keysSafe) (stack ▸ childSafe constantSafe)
      ((read_saved r m _ _ constantSafe).trans constant) (by rw [link]; decide)
  refine ⟨after, steps.tail ret, p.trans link, l.trans link, sp.trans stack,
    g.trans goroutine, ?_, by rw [writes, stack, link]⟩
  rw [result, key, seed]
  have savedByte : saved r m (r 12) = m (r 12) := by
    have h := read_saved r m _ 1 byteSafe
    rw [readByte, readByte] at h
    simpa using congrArg (BitVec.truncate 8) h
  have key0 : readLE (saved r m) hashKey 8 = readLE m hashKey 8 :=
    read_saved r m _ _ (fun i hi => keysSafe i (by omega))
  have key1 : readLE (saved r m) (hashKey + 8) 8 = readLE m (hashKey + 8) 8 :=
    read_saved r m _ _ (keysSafe.field 8 8 (by decide))
  rw [savedByte, key0, key1]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash
