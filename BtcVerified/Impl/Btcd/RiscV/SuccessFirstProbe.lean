import BtcVerified.Impl.Btcd.RiscV.SuccessDirectory
import BtcVerified.Impl.Btcd.RiscV.SuccessGroupMatch
import BtcVerified.Impl.Btcd.RiscV.SuccessProbeMiss

/-!
  # The first ordinary-directory probe in the linked Go map lookup

  The lookup resumes at +102 with the complete hash in x10. The directory and
  group layout below describe the bytes in that initial memory.

  Checked claims:
  * The lookup reaches the first candidate test with the mask for the selected
    group's control bytes, saving six words in the runtime frame.
  * When all eight lanes differ from the tag and at least one is vacant, the
    linked RET restores the caller frame and returns Go's zero-value address and false flag.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe

/-- The table mask selects the first group from the hash bits above the seven-bit tag. -/
def offset (m : Memory) (table hash : Word) : Word := readLE m (table + 24) 8 &&& (hash >>> 7)

/-- The first probe reads the control word at this selected group address. -/
def group (m : Memory) (table groups hash : Word) : Word :=
  GroupMatch.groupAddress groups (offset m table hash)

/-- The directory and group probe leave six words in the lookup frame. -/
def memory (m : Memory) (sp table groups hash : Word) : Memory :=
  let dir := Directory.probeMemory m sp table (readLE m (table + 24) 8) (hash &&& 127)
  store64 (store64 (store64 dir (sp + 48) 0) (sp + 56) (offset m table hash))
    (sp + 96) (group m table groups hash)

/-- Bytes in the initial lookup memory select a table and describe its first
group. The runtime frame is disjoint from the instructions and the data reread after spills. -/
structure View (m : Memory) (sp hash owner table groups control : Word) : Prop where
  /-- The lookup text is mapped. -/
  code : Text.Mapped MapLookup.entry MapLookup.image m
  /-- The saved map argument points to the represented map. -/
  savedMap : readLE m (sp + 120) 8 = owner
  /-- A nonzero directory length selects the ordinary table path. -/
  ordinary : readLE m (owner + 24) 8 ≠ 0
  /-- The chosen directory slot contains the represented table. -/
  selected : Directory.tableAt m owner (Directory.index m owner hash) = table
  /-- The saved type argument points to the linked map type. -/
  savedType : readLE m (sp + 112) 8 = mapType
  /-- The map type records the linked group stride. -/
  stride : readLE m (mapType + 80) 8 = ProbeData.groupSize
  /-- The selected table points to its group array. -/
  dataPtr : readLE m (table + 16) 8 = groups
  /-- The selected group begins with the eight control bytes. -/
  ctrl : readLE m (group m table groups hash) 8 = control
  /-- The repeated one bytes are readable at the linked address. -/
  ones : readLE m ProbeData.onesAddr 8 = ProbeData.ones
  /-- The negated repeated one bytes are readable at the linked address. -/
  negOnes : readLE m ProbeData.negOnesAddr 8 = ProbeData.negOnes
  /-- The lane high bits are readable at the linked address. -/
  high : readLE m ProbeData.highBitsAddr 8 = ProbeData.highBits
  /-- The lookup's writes lie outside its instructions. -/
  codeSafe : DisjointRead sp 104 MapLookup.entry MapLookup.image.size
  /-- The lookup's frame is disjoint from the table, selected control word and literals. -/
  safe : ∀ a ∈ [table + 24, mapType + 80, table + 16, group m table groups hash,
    ProbeData.onesAddr, ProbeData.negOnesAddr, ProbeData.highBitsAddr], DisjointRead sp 104 a 8

private theorem directoryRead (m : Memory) (sp table mask tag a : Word) (n : Nat)
    (safe : DisjointRead sp 104 a n) :
    readLE (Directory.probeMemory m sp table mask tag) a n = readLE m a n :=
  ((safe.storeField 40 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 72 8 (by decide)).read_store _ _).trans
      ((safe.storeField 88 8 (by decide)).read_store _ _)

/-- The first probe leaves every read outside the 104-byte runtime frame unchanged. -/
theorem read_memory (m : Memory) (sp table groups hash a : Word) (n : Nat)
    (safe : DisjointRead sp 104 a n) : readLE (memory m sp table groups hash) a n = readLE m a n :=
  ((safe.storeField 96 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 56 8 (by decide)).read_store _ _).trans <|
      ((safe.storeField 48 8 (by decide)).read_store _ _).trans (directoryRead _ _ _ _ _ _ _ safe)

private theorem directoryMapped {base : Word} {bytes : Array (BitVec 8)}
    (m : Memory) (sp table mask tag : Word)
    (code : Text.Mapped base bytes m) (safe : DisjointRead sp 104 base bytes.size) :
    Text.Mapped base bytes (Directory.probeMemory m sp table mask tag) :=
  ((code.afterStore 8 table (safe.storeField 88 8 (by decide))).afterStore
    8 mask (safe.storeField 72 8 (by decide))).afterStore 8 tag (safe.storeField 40 8 (by decide))

private theorem hashTag (h : Word) : h &&& 127 = (h.truncate 7).zeroExtend 64 := by
  exact (BitVec.and_setWidth_allOnes 57 7 h).trans
    (BitVec.setWidth_eq_append (x := h.setWidth 7) (w := 64) (by decide)).symm

/-- From the hash return at +102, the lookup reaches +428 with the selected
table, offset, key, tag and computed candidate mask. Its frame records precisely the six spills. -/
theorem reaches_candidate_loop (r : Nat → Word) (m : Memory) (owner table groups control : Word)
    (v : View m (r 2) (r 10) owner table groups control) :
    Arrives ⟨MapLookup.entry + 102, r, m⟩ (fun s =>
      s.pc = MapLookup.entry + 428 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 5 = table ∧ s.regs 6 = readLE m (table + 24) 8 ∧
      s.regs 7 = offset m table (r 10) ∧ s.regs 8 = r 10 &&& 127 ∧
      s.regs 9 = mapType ∧ s.regs 10 = readLE m (r 2 + 128) 8 ∧ s.regs 11 = 0 ∧
      s.regs 12 = GroupMatch.candidateMask control ((r 10).truncate 7) ∧
      s.regs 14 = ProbeData.highBits ∧ readLE s.mem (r 2 + 96) 8 = group m table groups (r 10) ∧
      s.mem = memory m (r 2) table groups (r 10)) := by
  have maskSafe := (v.safe (table + 24) (by simp)).storeField 88 8 (by decide)
  obtain ⟨⟨pc, regs, mem⟩, first, pcEq, tab, mask, off, tag, typ, key, seq, sp, _, g, writes⟩ :=
    Directory.starts_first_probe r m owner v.code v.savedMap v.ordinary v.codeSafe
      (v.selected ▸ maskSafe)
  change pc = _ at pcEq
  change mem = _ at writes
  simp only [v.selected] at tab mask off writes
  subst pc mem
  apply Arrives.prepend first
  let dir := Directory.probeMemory m (r 2) table (readLE m (table + 24) 8) (r 10 &&& 127)
  have read (a : Word) (ha : DisjointRead (r 2) 104 a 8) : readLE dir a 8 = readLE m a 8 :=
    directoryRead _ _ _ _ _ _ _ ha
  have code := directoryMapped m (r 2) table (readLE m (table + 24) 8) (r 10 &&& 127)
    v.code v.codeSafe
  change regs 2 = r 2 at sp
  change regs 11 = 0 at seq
  change regs 8 = r 10 &&& 127 at tag
  change regs 9 = readLE m (r 2 + 112) 8 at typ
  change regs 7 = offset m table (r 10) at off
  have addr : GroupMatch.groupAddress groups (regs 7) = group m table groups (r 10) :=
    congrArg (GroupMatch.groupAddress groups) off
  have safe : ∀ a ∈ [mapType + 80, regs 5 + 16, GroupMatch.groupAddress groups (regs 7),
        ProbeData.onesAddr, ProbeData.negOnesAddr, ProbeData.highBitsAddr],
      DisjointRead (regs 2) 104 a 8 := by
    rw [sp, tab, addr]
    intro a ha
    exact v.safe a (List.mem_cons_of_mem _ ha)
  obtain ⟨s, path, pcEq, result, _, high, _, pointer, memEq, rest⟩ :=
    GroupMatch.arrives_with_mask regs dir groups control ((r 10).truncate 7) code
      (typ.trans v.savedType) (tag.trans (hashTag _))
      ((read _ (v.safe _ (by simp))).trans v.stride)
      (by rw [tab]; exact (read _ (v.safe _ (by simp))).trans v.dataPtr)
      (by rw [addr]; exact (read _ (v.safe _ (by simp))).trans v.ctrl)
      ((read _ (v.safe _ (by simp))).trans v.ones)
      ((read _ (v.safe _ (by simp))).trans v.negOnes)
      ((read _ (v.safe _ (by simp))).trans v.high) (sp ▸ v.codeSafe) safe
  refine ⟨s, path, pcEq, (rest 2 (by decide)).trans sp, (rest 27 (by decide)).trans g,
    (rest 5 (by decide)).trans tab, (rest 6 (by decide)).trans mask, (rest 7 (by decide)).trans off,
    (rest 8 (by decide)).trans tag, (rest 9 (by decide)).trans (typ.trans v.savedType),
    (rest 10 (by decide)).trans key, (rest 11 (by decide)).trans seq, result, high, ?_, ?_⟩
  · simpa only [sp, addr] using pointer
  · change s.mem = store64 (store64 (store64 dir (regs 2 + 48) (regs 11))
      (regs 2 + 56) (regs 7)) (regs 2 + 96) (GroupMatch.groupAddress groups (regs 7)) at memEq
    simpa only [sp, seq, off] using! memEq

/-- The lookup's six writes preserve the saved return address at the bottom of its frame. -/
theorem read_link (m : Memory) (sp table groups hash : Word) :
    readLE (memory m sp table groups hash) sp 8 = readLE m sp 8 := by
  suffices h : readLE (memory m sp table groups hash) (sp + 0) 8 = readLE m (sp + 0) 8 by
    rw [show sp + 0 = sp from BitVec.add_zero sp] at h
    exact h
  simp (disch := decide) only [memory, Directory.probeMemory, DisjointRead.read_field]

/-- Any byte image outside the runtime frame remains mapped after all six first-probe spills. -/
theorem mapped_memory {base : Word} {bytes : Array (BitVec 8)}
    (m : Memory) (sp table groups hash : Word)
    (code : Text.Mapped base bytes m) (safe : DisjointRead sp 104 base bytes.size) :
    Text.Mapped base bytes (memory m sp table groups hash) :=
  (((directoryMapped m sp table (readLE m (table + 24) 8) (hash &&& 127) code safe).afterStore
    8 0 (safe.storeField 48 8 (by decide))).afterStore 8 (offset m table hash)
    (safe.storeField 56 8 (by decide))).afterStore 8 (group m table groups hash)
    (safe.storeField 96 8 (by decide))

/-- When every control byte in the selected first group differs from the tag and
one lane is vacant, the linked lookup returns false and the runtime zero-value address.
It restores the saved link, stack and goroutine, leaving just the six frame spills. -/
theorem first_group_miss (r : Nat → Word) (m : Memory) (owner table groups control : Word)
    (v : View m (r 2) (r 10) owner table groups control)
    (noMatch : ∀ i : Fin 8, control.extractLsb' (8 * i.val) 8 ≠ ((r 10).truncate 7).zeroExtend 8)
    (vacant : ∃ i : Fin 8, control.extractLsb' (8 * i.val) 8 = 0x80)
    (aligned : readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8) :
    Finishes ⟨MapLookup.entry + 102, r, m⟩ (fun s =>
      s.pc = readLE m (r 2) 8 ∧ s.regs 1 = readLE m (r 2) 8 ∧ s.regs 2 = r 2 + 104 ∧
      s.regs 10 = ProbeData.zeroVal ∧ s.regs 11 = 0 ∧ s.regs 27 = r 27 ∧
      s.mem = memory m (r 2) table groups (r 10)) := by
  obtain ⟨⟨pc, regs, mem⟩, path, pcEq, sp, goroutine, _, _, _, _, _, _, _, mask, high,
      ptr, writes⟩ := reaches_candidate_loop r m owner table groups control v
  change pc = _ at pcEq
  change mem = _ at writes
  subst pc mem
  apply Finishes.prepend path
  let out := memory m (r 2) table groups (r 10)
  change regs 2 = r 2 at sp
  change regs 27 = r 27 at goroutine
  change readLE out (r 2 + 96) 8 = group m table groups (r 10) at ptr
  have ctrl : readLE out (readLE out (regs 2 + 96) 8) 8 = control := by
    rw [sp, ptr]
    exact (read_memory _ _ _ _ _ _ _ (v.safe _ (by simp))).trans v.ctrl
  have link : readLE out (regs 2) 8 = readLE m (r 2) 8 := by
    rw [sp]
    exact read_link ..
  obtain ⟨i, empty⟩ := vacant
  simpa only [sp, goroutine, out, read_link] using ProbeMiss.returns_miss regs out control
    (mapped_memory m (r 2) table groups (r 10) v.code v.codeSafe)
    (mask.trans ((GroupMatch.mask_eq_zero_iff _ _).mpr noMatch)) high ctrl
    (ProbeMiss.vacant_lane control i empty) (by rwa [link])

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe
