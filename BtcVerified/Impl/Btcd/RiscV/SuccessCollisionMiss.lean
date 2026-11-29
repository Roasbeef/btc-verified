import BtcVerified.Impl.Btcd.RiscV.SuccessLookupReturn

/-!
  # Rejecting a colliding byte key in the first group

  Go's lookup inspects the inline key even when the control byte has the
  requested seven-bit tag. If the query differs and the group contains no
  other candidate, a vacant lane terminates the retry.

  Checked claims:
  * A lookup from runtime.mapaccess2 entry rejects the single candidate's
    unequal byte through runtime.memequal8 and returns false.
  * The return restores the entry link, stack and goroutine. The two candidate
    spills, six first-probe spills and five hash-path spills account for all writes.
  * With the replay seed and process keys, 0x54 and 0x89 choose group thirteen
    and tag 0x49. The represented lane containing 0x89 rejects query 0x54.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.CollisionMiss

open FirstProbe

private theorem mapped_after_candidate (m : Memory) (sp table groups hash control : Word)
    (i : Fin 8) (code : Text.Mapped MapLookup.entry MapLookup.image m)
    (safe : DisjointRead sp 104 MapLookup.entry MapLookup.image.size) :
    Text.Mapped MapLookup.entry MapLookup.image (hitMemory m sp table groups hash control i) :=
  ((mapped_memory _ _ _ _ _ code safe).afterStore 8 (GroupMatch.candidateMask control
    (hash.truncate 7)) (safe.storeField 64 8 (by decide))).afterStore 8
    (ProbeKey.slot (group m table groups hash) i) (safe.storeField 80 8 (by decide))

private theorem saved_group (m : Memory) (sp table groups hash control : Word) (i : Fin 8) :
    readLE (hitMemory m sp table groups hash control i) (sp + 96) 8 =
      group m table groups hash := by
  simp (disch := decide) only [hitMemory, memory, DisjointRead.read_field, readLE_store64]

private theorem saved_link (m : Memory) (sp table groups hash control : Word) (i : Fin 8) :
    readLE (hitMemory m sp table groups hash control i) sp 8 = readLE m sp 8 := by
  have saved : readLE (hitMemory m sp table groups hash control i) (sp + 0) 8 =
      readLE (memory m sp table groups hash) (sp + 0) 8 := by
    simp (disch := decide) only [hitMemory, DisjointRead.read_field]
  rw [show sp + 0 = sp from BitVec.add_zero _] at saved
  exact saved.trans (read_link ..)

private theorem finish_retry (r : Nat → Word) (m : Memory)
    (sp hash owner table groups control : Word)
    (i : Fin 8) (v : View m sp hash owner table groups control) (stack : r 2 = sp)
    (zero : r 12 = 0)
    (reloaded : ProbeKey.Reloaded
      ⟨MapLookup.entry + 428, r, hitMemory m sp table groups hash control i⟩)
    (vacant : ∃ j : Fin 8, control.extractLsb' (8 * j.val) 8 = 0x80)
    (aligned : readLE m sp 8 &&& ~~~1 = readLE m sp 8) :
    Finishes ⟨MapLookup.entry + 428, r, hitMemory m sp table groups hash control i⟩ (fun s =>
      s.pc = readLE m sp 8 ∧ s.regs 1 = readLE m sp 8 ∧ s.regs 2 = sp + 104 ∧
      s.regs 10 = ProbeData.zeroVal ∧ s.regs 11 = 0 ∧ s.regs 27 = r 27 ∧
      s.mem = hitMemory m sp table groups hash control i) := by
  let out := hitMemory m sp table groups hash control i
  obtain ⟨_, _, _, _, _, _, high, _⟩ := reloaded
  change r 14 = readLE out ProbeData.highBitsAddr 8 at high
  have literal : readLE out ProbeData.highBitsAddr 8 = ProbeData.highBits :=
    (read_hitMemory _ _ _ _ _ _ _ _ _ (v.safe _ (by simp))).trans v.high
  have ctrl : readLE out (readLE out (r 2 + 96) 8) 8 = control := by
    rw [stack, show readLE out (sp + 96) 8 = group m table groups hash from saved_group ..]
    exact (read_hitMemory _ _ _ _ _ _ _ _ _ (v.safe _ (by simp))).trans v.ctrl
  have link : readLE out (r 2) 8 = readLE m sp 8 := by
    rw [stack]; exact saved_link ..
  obtain ⟨j, empty⟩ := vacant
  have ret := ProbeMiss.returns_miss r out control
    (mapped_after_candidate _ _ _ _ _ _ _ v.code v.codeSafe) zero (high.trans literal) ctrl
    (ProbeMiss.vacant_lane _ _ empty) (by rwa [link])
  simpa only [stack, out, saved_link] using ret

/-- If the computed mask selects just one lane, its control byte genuinely
matches the hash tag. A subtraction borrow cannot be the only candidate. -/
theorem singleton_tag (control : Word) (tag : BitVec 7) (i : Fin 8)
    (one : GroupMatch.candidateMask control tag = ProbeKey.laneBit i) :
    control.extractLsb' (8 * i.val) 8 = tag.zeroExtend 8 := by
  by_contra ne
  have distinct (j : Fin 8) (eq : control.extractLsb' (8 * j.val) 8 = tag.zeroExtend 8) :
      j = i := by
    have marked := GroupMatch.matching_lane_set control tag j eq
    rw [one] at marked
    exact (show ∀ i j : Fin 8, (ProbeKey.laneBit i).getLsbD (8 * j.val + 7) = true → j = i
      by decide) i j marked
  have noMatch (j : Fin 8) : control.extractLsb' (8 * j.val) 8 ≠ tag.zeroExtend 8 :=
    fun eq => ne (distinct j eq ▸ eq)
  have empty := (GroupMatch.mask_eq_zero_iff _ _).mpr noMatch
  exact (show ∀ i : Fin 8, ProbeKey.laneBit i ≠ 0 by decide) i (one.symm.trans empty)

private theorem after_hash (r : Nat → Word) (m : Memory) (owner table groups control : Word)
    (i : Fin 8) (v : View m (r 2) (r 10) owner table groups control)
    (k : KeyView m (r 2) (readLE m (r 2 + 128) 8) (ProbeKey.slot (group m table groups (r 10)) i))
    (one : GroupMatch.candidateMask control ((r 10).truncate 7) = ProbeKey.laneBit i)
    (different : m (readLE m (r 2 + 128) 8) ≠ m (ProbeKey.slot (group m table groups (r 10)) i))
    (vacant : ∃ j : Fin 8, control.extractLsb' (8 * j.val) 8 = 0x80)
    (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    Finishes ⟨MapLookup.entry + 102, r, m⟩ (fun s => s.pc = readLE m (r 2) 8 ∧
      s.regs 1 = readLE m (r 2) 8 ∧ s.regs 2 = r 2 + 104 ∧ s.regs 10 = ProbeData.zeroVal ∧
      s.regs 11 = 0 ∧ s.regs 27 = r 27 ∧
      s.mem = hitMemory m (r 2) table groups (r 10) control i) := by
  have lane : ∀ j : Fin 8, (0 - ProbeKey.laneBit j) &&& ProbeKey.laneBit j = ProbeKey.laneBit j ∧
      ProbeKey.remaining (ProbeKey.laneBit j) = 0 := by decide
  obtain ⟨⟨pc, regs, mem⟩, path, hpc, sp, g, mask, hm, candidate, query, key⟩ :=
    candidate_view r m owner table groups control i v k (by dsimp only; rw [one]; exact (lane i).1)
      aligned
  dsimp only at hpc sp g mask hm candidate query key
  subst pc mem
  apply Finishes.prepend path
  have checked := ProbeKey.checks_candidate regs _ _ i candidate
  rw [ite_eq_right (fun eq => different (query.symm.trans (eq.trans key)))] at checked
  obtain ⟨⟨pc, retry, mem⟩, path, hpc, stack, g', left, _, _, writes, reload⟩ := checked
  dsimp only at hpc stack g' left writes reload
  have done : retry 12 = 0 := left.trans ((congrArg ProbeKey.remaining (mask.trans one)).trans
    (lane i).2)
  have memEq : mem = hitMemory m (r 2) table groups (r 10) control i := by
    simpa only [ProbeKey.candidateMemory, sp, mask] using! writes
  clear writes
  subst pc mem
  apply Finishes.prepend path
  simpa only [g', g] using finish_retry retry m (r 2) (r 10) owner table groups control i v
    (stack.trans sp) done reload vacant aligned

/-- With a single matching candidate, a different inline key byte and a vacant
lane, the lookup from its original entry retires RET with the zero-value pointer
and false. It restores the caller's link, stack and goroutine, and all memory
outside the combined frames retains its entry contents. -/
theorem returns_false (r : Nat → Word) (m : Memory) (table groups control : Word) (i : Fin 8)
    (v : LookupEntry.Layout r m table groups control)
    (k : KeyView m (Hash8.frame (MapLookup.frame (r 2))) (r 12)
      (ProbeKey.slot (group m table groups (LookupEntry.opcodeHash r m)) i) 168)
    (one : GroupMatch.candidateMask control ((LookupEntry.opcodeHash r m).truncate 7) =
      ProbeKey.laneBit i)
    (different : m (r 12) ≠ m (ProbeKey.slot (group m table groups (LookupEntry.opcodeHash r m)) i))
    (vacant : ∃ j : Fin 8, control.extractLsb' (8 * j.val) 8 = 0x80) :
    Finishes ⟨MapLookup.entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧
      s.regs 2 = r 2 ∧ s.regs 10 = ProbeData.zeroVal ∧ s.regs 11 = 0 ∧ s.regs 27 = r 27 ∧
      s.mem = hitMemory (LookupEntry.memory r m) (MapLookup.frame (r 2)) table groups
        (LookupEntry.opcodeHash r m) control i ∧
      ∀ a n, MapLookup.OutsideHashFrames (r 2) a n → readLE s.mem a n = readLE m a n) := by
  let key := ProbeKey.slot (group m table groups (LookupEntry.opcodeHash r m)) i
  obtain ⟨⟨_, regs, _⟩, path, rfl, sp, g, hash, rfl, view⟩ :=
    LookupEntry.reaches_probe r m table groups control v
  dsimp only at sp g hash view
  apply Finishes.prepend path
  have link := (LookupEntry.saved_arguments r m).1
  have savedKey := (LookupEntry.saved_arguments r m).2.2.2
  have query : readLE (LookupEntry.memory r m) (regs 2 + 128) 8 = r 12 := by rw [sp, savedKey]
  have slotEq : ProbeKey.slot (group (LookupEntry.memory r m) table groups (regs 10)) i = key := by
    rw [hash, LookupEntry.group_memory r m table groups control v]
  have byte (a : Word) (h : MapLookup.OutsideHashFrames (r 2) a 1) :
      LookupEntry.memory r m a = m a := by
    have b := LookupEntry.read_memory r m a 1 h
    rw [readByte, readByte] at b
    simpa using congrArg (BitVec.truncate 8) b
  have ne : LookupEntry.memory r m (r 12) ≠ LookupEntry.memory r m key := by
    rw [byte _ (k.safe _ _ (by simp [keyRanges])), byte _ (k.safe _ _ (by simp [keyRanges, key]))]
    exact different
  have aligned : readLE (LookupEntry.memory r m) (regs 2) 8 &&& ~~~1 =
      readLE (LookupEntry.memory r m) (regs 2) 8 := by rw [sp, link]; exact v.aligned
  obtain ⟨before, after, p, ins, ret, pc, ra, stack, pointer, flag, goroutine, writes⟩ :=
    after_hash regs (LookupEntry.memory r m) (r 11) table groups control i view
      (by rw [query, slotEq, sp]; exact LookupReturn.keyView r m key k) (hash ▸ one)
      (by rw [query, slotEq]; exact ne) vacant aligned
  have unwind : MapLookup.frame (r 2) + 104 = r 2 := by
    unfold MapLookup.frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [sp, link] at pc ra
  rw [sp, unwind] at stack
  rw [sp, hash] at writes
  refine ⟨before, after, p, ins, ret, pc, ra, stack, pointer, flag, goroutine.trans g, writes, ?_⟩
  intro a n safe
  rw [writes, read_hitMemory _ _ _ _ _ _ _ _ _ (LookupEntry.probeSafe safe)]
  exact LookupEntry.read_memory r m a n safe

/-- The replay's opcode hash uses its fixed seed and two process key words. -/
def replayHash (b : BitVec 8) : Word :=
  ByteHash.hash b 0x123456789abcdef 0x1020304050607080 0x8877665544332211

/-- With the replay's seed and process keys, both opcode bytes select group
thirteen and tag 0x49. Its control word marks only the first lane. -/
theorem replay_collision :
    (replayHash 0x54).truncate 7 = 0x49 ∧ (replayHash 0x89).truncate 7 = 0x49 ∧
    ((15 : Word) &&& (replayHash 0x54 >>> 7)) = 13 ∧
    ((15 : Word) &&& (replayHash 0x89 >>> 7)) = 13 ∧
    GroupMatch.candidateMask 0x80808009255d7b49 0x49 = ProbeKey.laneBit 0 := by decide

/-- With the replay's live map layout and seed, runtime.mapaccess2 returns false
for query 0x54 after finding the different key 0x89 in the first slot of group thirteen. -/
theorem returns_false_for_0x54 (r : Nat → Word) (m : Memory) (table groups : Word)
    (v : LookupEntry.Layout r m table groups 0x80808009255d7b49)
    (k : KeyView m (Hash8.frame (MapLookup.frame (r 2))) (r 12)
      (ProbeKey.slot (GroupMatch.groupAddress groups 13) 0) 168)
    (query : m (r 12) = 0x54) (seed : readLE m (r 11 + 8) 8 = 0x123456789abcdef)
    (key₀ : readLE m hashKey 8 = 0x1020304050607080)
    (key₁ : readLE m (hashKey + 8) 8 = 0x8877665544332211)
    (mask : readLE m (table + 24) 8 = 15)
    (resident : m (ProbeKey.slot (GroupMatch.groupAddress groups 13) 0) = 0x89) :
    Finishes ⟨MapLookup.entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 27 = r 27 ∧ s.regs 10 = ProbeData.zeroVal ∧ s.regs 11 = 0 ∧
      ∀ a n, MapLookup.OutsideHashFrames (r 2) a n → readLE s.mem a n = readLE m a n) := by
  have hash : LookupEntry.opcodeHash r m = replayHash 0x54 := by
    unfold LookupEntry.opcodeHash replayHash
    rw [query, seed, key₀, key₁]
  have groupEq : group m table groups (LookupEntry.opcodeHash r m) =
      GroupMatch.groupAddress groups 13 := by
    unfold group offset
    rw [mask, hash]
    exact congrArg (GroupMatch.groupAddress groups) replay_collision.2.2.1
  have onlyLane : GroupMatch.candidateMask 0x80808009255d7b49
      ((LookupEntry.opcodeHash r m).truncate 7) = ProbeKey.laneBit 0 := by
    rw [hash, replay_collision.1]; exact replay_collision.2.2.2.2
  have different : m (r 12) ≠
      m (ProbeKey.slot (group m table groups (LookupEntry.opcodeHash r m)) 0) := by
    rw [query, groupEq, resident]
    decide
  obtain ⟨before, after, p, ins, stepRet, pc, ra, sp, ptr, flag, g, _, outside⟩ :=
    returns_false r m table groups 0x80808009255d7b49 0 v (groupEq ▸ k) onlyLane different
      ⟨5, by decide⟩
  exact ⟨before, after, p, ins, stepRet, pc, ra, sp, g, ptr, flag, outside⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.CollisionMiss
