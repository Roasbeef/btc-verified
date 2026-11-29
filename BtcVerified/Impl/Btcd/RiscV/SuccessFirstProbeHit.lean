import BtcVerified.Impl.Btcd.RiscV.SuccessFirstProbe
import BtcVerified.Impl.Btcd.RiscV.SuccessProbeKey

/-!
  # A first-group byte-key hit in the linked Go map lookup

  A control byte matching the hash tag selects a candidate for key equality.
  The first matching control byte is always the first candidate, even when
  subtraction sets additional candidate bits in later lanes.

  Checked claims:
  * When the first matching lane contains the query byte, the probe from +102
    retires RET with the inline element address and true.
  * The lookup and its equality call leave precisely eight spilled words in the
    lookup frame and preserve every read outside that frame.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe

/-- The first control byte equal to the tag supplies the lowest set bit of the candidate mask. -/
theorem first_match_lowest (control : Word) (tag : BitVec 7) (i : Fin 8)
    (sameTag : control.extractLsb' (8 * i.val) 8 = tag.zeroExtend 8)
    (earlier : ∀ j : Fin 8, j.val < i.val → control.extractLsb' (8 * j.val) 8 ≠ tag.zeroExtend 8) :
    let mask := GroupMatch.candidateMask control tag
    (0 - mask) &&& mask = ProbeKey.laneBit i := by
  have lanes : ∀ j ∈ List.range 8, j < i.val →
      control.extractLsb' (8 * j) 8 ≠ tag.zeroExtend 8 :=
    fun j hj => earlier ⟨j, List.mem_range.mp hj⟩
  simp [List.range_succ] at lanes
  obtain ⟨i, hi⟩ := i
  dsimp only at lanes sameTag ⊢
  interval_cases i <;>
    simp only [ProbeKey.laneBit, GroupMatch.candidateMask, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add] <;> bv_decide

/-- The ranges read to locate the slot and call its byte equality function. -/
def keyRanges (query key : Word) : List (Word × Nat) :=
  [(Equal8.entry, Equal8.image.size), (ProbeData.tableAddr, ProbeData.table.size),
    (ProbeData.deBruijnAddr, 8), (mapType + 48, 8), (mapType + 88, 8), (mapType + 96, 8),
    (mapType + 104, 4), (ProbeData.keyType + 24, 8), (ProbeData.equalDescriptor, 8),
    (query, 1), (key, 1)]

/-- The initial memory maps the byte equality routine, the lane table and
the inline byte-key map type. All these reads survive the lookup's frame writes. -/
structure KeyView (m : Memory) (sp query key : Word) (frameSize : Nat := 104) : Prop where
  /-- The equality routine is mapped. -/
  equalCode : Text.Mapped Equal8.entry Equal8.image m
  /-- The live trailing-zero lookup table contains the linked bytes. -/
  table : Text.Mapped ProbeData.tableAddr ProbeData.table m
  /-- The arithmetic multiplier matches the linked literal. -/
  multiplier : readLE m ProbeData.deBruijnAddr 8 = ProbeData.deBruijn
  /-- The map's slots have the linked stride. -/
  stride : readLE m (mapType + 88) 8 = ProbeData.slotSize
  /-- The element lies at the linked offset from its slot. -/
  element : readLE m (mapType + 96) 8 = ProbeData.elemOffset
  /-- The map stores inline keys and elements. -/
  flags : readLE m (mapType + 104) 4 = ProbeData.typeFlags
  /-- The map key is the linked byte type. -/
  keyType : readLE m (mapType + 48) 8 = ProbeData.keyType
  /-- The key type points to the linked equality descriptor. -/
  equalPtr : readLE m (ProbeData.keyType + 24) 8 = ProbeData.equalDescriptor
  /-- The function descriptor points to the byte equality routine. -/
  equalFn : readLE m ProbeData.equalDescriptor 8 = Equal8.entry
  /-- All the code, static data and compared bytes lie outside the frame. -/
  safe : ∀ a n, (a, n) ∈ keyRanges query key → DisjointRead sp frameSize a n

/-- The hit path saves its candidate mask and slot address after the first probe's six spills. -/
def hitMemory (m : Memory) (sp table groups hash control : Word) (i : Fin 8) : Memory :=
  let mask := GroupMatch.candidateMask control (hash.truncate 7)
  let key := ProbeKey.slot (group m table groups hash) i
  store64 (store64 (memory m sp table groups hash) (sp + 64) mask) (sp + 80) key

/-- A first-candidate hit preserves every read outside the 104-byte runtime frame. -/
theorem read_hitMemory (m : Memory) (sp table groups hash control a : Word) (i : Fin 8) (n : Nat)
    (safe : DisjointRead sp 104 a n) :
    readLE (hitMemory m sp table groups hash control i) a n = readLE m a n :=
  ((safe.storeField 80 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 64 8 (by decide)).read_store _ _).trans (read_memory _ _ _ _ _ _ _ safe)

/-- The first probe reaches the lowest candidate with its concrete slot, original
query and key bytes, and the mapped equality routine ready for either comparison outcome. -/
theorem candidate_view (r : Nat → Word) (m : Memory) (owner table groups control : Word)
    (i : Fin 8) (v : View m (r 2) (r 10) owner table groups control)
    (k : KeyView m (r 2) (readLE m (r 2 + 128) 8) (ProbeKey.slot (group m table groups (r 10)) i))
    (low : let mask := GroupMatch.candidateMask control ((r 10).truncate 7)
           (0 - mask) &&& mask = ProbeKey.laneBit i)
    (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    let base := group m table groups (r 10)
    let key := ProbeKey.slot base i
    Arrives ⟨MapLookup.entry + 102, r, m⟩ (fun s => s.pc = MapLookup.entry + 428 ∧
      s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 12 = GroupMatch.candidateMask control ((r 10).truncate 7) ∧
      s.mem = memory m (r 2) table groups (r 10) ∧ ProbeKey.Candidate s.regs s.mem base i ∧
      s.mem (s.regs 10) = m (readLE m (r 2 + 128) 8) ∧ s.mem key = m key) := by
  obtain ⟨⟨pc, regs, mem⟩, path, pcEq, sp, goroutine, _, _, _, _, typ, query, _, mask, _, ptr,
      writes⟩ := reaches_candidate_loop r m owner table groups control v
  change pc = _ at pcEq
  change mem = _ at writes
  subst pc mem
  apply Arrives.prepend path
  let out := memory m (r 2) table groups (r 10)
  let selected := group m table groups (r 10)
  let key := ProbeKey.slot selected i
  let queryPtr := readLE m (r 2 + 128) 8
  change regs 2 = r 2 at sp
  change regs 27 = r 27 at goroutine
  change regs 10 = queryPtr at query
  change regs 12 = GroupMatch.candidateMask control ((r 10).truncate 7) at mask
  change readLE out (r 2 + 96) 8 = selected at ptr
  have read (a : Word) (n : Nat) (ha : (a, n) ∈ keyRanges queryPtr key) :
      readLE out a n = readLE m a n := read_memory _ _ _ _ _ _ _ (k.safe _ _ ha)
  have mapped {base : Word} {bytes : Array (BitVec 8)} (code : Text.Mapped base bytes m)
      (ha : DisjointRead (r 2) 104 base bytes.size) : Text.Mapped base bytes out :=
    mapped_memory _ _ _ _ _ code ha
  have frame (off : Word) (safe : DisjointRead (r 2) 104 (r 2 + off) 8) :
      readLE out (regs 2 + off) 8 = readLE m (r 2 + off) 8 := by
    rw [sp]
    exact read_memory _ _ _ _ _ _ _ safe
  have outside (off : Word) (h : ∀ j : Fin 8, 104 ≤ (off + BitVec.ofNat 64 j.val - 0).toNat) :
      DisjointRead (r 2) 104 (r 2 + off) 8 := by
    have a := DisjointRead.atOffsets (r 2) (dst := 0) h
    rwa [show r 2 + 0 = r 2 from BitVec.add_zero _] at a
  have link : readLE out (regs 2) 8 = readLE m (r 2) 8 := by
    rw [sp]
    exact read_link ..
  have candidate : ProbeKey.Candidate regs out selected i := {
    low := mask ▸ low
    typeReg := typ
    code := mapped v.code v.codeSafe
    equalCode := mapped k.equalCode (k.safe _ _ (by simp [keyRanges]))
    table := mapped k.table (k.safe _ _ (by simp [keyRanges]))
    multiplier := (read _ _ (by simp [keyRanges])).trans k.multiplier
    groupPtr := sp ▸ ptr
    savedType := (frame 112 (outside _ (by decide))).trans v.savedType
    savedQuery := (frame 128 (outside _ (by decide))).trans query.symm
    aligned := link ▸ aligned
    stride := (read _ _ (by simp [keyRanges])).trans k.stride
    element := (read _ _ (by simp [keyRanges])).trans k.element
    flags := (read _ _ (by simp [keyRanges])).trans k.flags
    keyType := (read _ _ (by simp [keyRanges])).trans k.keyType
    equalPtr := (read _ _ (by simp [keyRanges])).trans k.equalPtr
    equalFn := (read _ _ (by simp [keyRanges])).trans k.equalFn
    safe := by
      intro a n ha
      rw [query] at ha
      change (a, n) ∈ (MapLookup.entry, MapLookup.image.size) :: keyRanges queryPtr key at ha
      rw [sp]
      rcases List.mem_cons.mp ha with eq | rest
      · cases eq
        exact v.codeSafe.storeField 64 24 (by decide)
      · exact (k.safe a n rest).storeField 64 24 (by decide) }
  have byte (a : Word) (ha : (a, 1) ∈ keyRanges queryPtr key) : out a = m a := by
    have keep := read a 1 ha
    rw [readByte, readByte] at keep
    simpa using congrArg (BitVec.truncate 8) keep
  refine ⟨_, .refl, rfl, sp, goroutine, mask, rfl, candidate, ?_, byte key (by simp [keyRanges])⟩
  exact (congrArg out query).trans (byte queryPtr (by simp [keyRanges]))

/-- If the first group lane with the query's tag holds the query byte, then the
lookup from its hash return retires RET with true and that slot's element address.
It restores the caller, saves the mask and slot address, and preserves the goroutine. -/
theorem first_group_hit (r : Nat → Word) (m : Memory) (owner table groups control : Word)
    (i : Fin 8)
    (v : View m (r 2) (r 10) owner table groups control)
    (k : KeyView m (r 2) (readLE m (r 2 + 128) 8) (ProbeKey.slot (group m table groups (r 10)) i))
    (sameTag : control.extractLsb' (8 * i.val) 8 = ((r 10).truncate 7).zeroExtend 8)
    (earlier : ∀ j : Fin 8, j.val < i.val →
      control.extractLsb' (8 * j.val) 8 ≠ ((r 10).truncate 7).zeroExtend 8)
    (equal : m (readLE m (r 2 + 128) 8) = m (ProbeKey.slot (group m table groups (r 10)) i))
    (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    Finishes ⟨MapLookup.entry + 102, r, m⟩ (fun s =>
      s.pc = readLE m (r 2) 8 ∧ s.regs 1 = readLE m (r 2) 8 ∧ s.regs 2 = r 2 + 104 ∧
      s.regs 27 = r 27 ∧ s.regs 10 = ProbeKey.slot (group m table groups (r 10)) i +
        ProbeData.elemOffset ∧ s.regs 11 = 1 ∧
      s.mem = hitMemory m (r 2) table groups (r 10) control i) := by
  obtain ⟨⟨pc, regs, mem⟩, path, pcEq, sp, goroutine, mask, writes, candidate, query, key⟩ :=
    candidate_view r m owner table groups control i v k
      (first_match_lowest _ _ _ sameTag earlier) aligned
  dsimp only at pcEq sp goroutine mask writes candidate query key
  subst pc mem
  apply Finishes.prepend path
  have live := query.trans (equal.trans key.symm)
  have hit := ProbeKey.checks_candidate regs _ _ i candidate
  rw [ite_eq_left live] at hit
  simpa only [sp, goroutine, read_link, ProbeKey.candidateMemory, mask] using! hit

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe
