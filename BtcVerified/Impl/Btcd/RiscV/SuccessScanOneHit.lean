import BtcVerified.Impl.Btcd.RiscV.SuccessScanTokenCall
import BtcVerified.Impl.Btcd.RiscV.SuccessLookupReturn

/-!
  # A nonempty OP_SUCCESSx scan from the linked entry to RET

  The ordinary success-opcode map can hold its 87 keys in one directory entry
  containing multiple groups. The live map seed and process hash keys determine
  which group a scan examines. This leaf covers a hit at that group's first matching tag.

  Checked claims:
  * A nonempty scanner invocation returns true through its linked RET when the first
    BIP342 success opcode is stored in the first matching slot of the selected group.
  * The scanner restores its caller's link, stack and goroutine and preserves every
    read outside the combined frames. The independent scan finds the opcode.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.OneHit

set_option maxRecDepth 8192

/-- The map hash for the input opcode uses the scanner's original map seed and process words. -/
def opcodeHash (m : Memory) (op : UInt8) : Word :=
  ByteHash.hash op.toBitVec (readLE m (readLE m mapSlot 8 + 8) 8)
    (readLE m hashKey 8) (readLE m (hashKey + 8) 8)

/-- The hit's selected slot follows the group mask and initial hash probe. -/
def key (m : Memory) (table groups : Word) (op : UInt8) (i : Fin 8) : Word :=
  ProbeKey.slot (FirstProbe.group m table groups (opcodeHash m op)) i

/-- Static and heap reads used to hash, select the single directory entry and inspect its group. -/
def ranges (m : Memory) (table groups : Word) (op : UInt8) : List (Word × Nat) :=
  let owner := readLE m mapSlot 8
  [(owner, 35), (mapType + 72, 8), (hashDescriptor, 8), (hashKey, 16), (hashConstantAddr, 8),
    (readLE m (owner + 16) 8, 8), (table + 24, 8), (mapType + 80, 8), (table + 16, 8),
    (FirstProbe.group m table groups (opcodeHash m op), 8),
    (ProbeData.onesAddr, 8), (ProbeData.negOnesAddr, 8), (ProbeData.highBitsAddr, 8)]

/-- Original scanner memory represents a nonempty, idle map with one directory
entry. It describes the live seed, group controls and inline key layout. -/
structure MapInput (r : Nat → Word) (m : Memory) (op : UInt8) (table groups control : Word)
    (i : Fin 8) : Prop where
  /-- The runtime lookup is mapped outside the frames. -/
  lookup : Text.Mapped MapLookup.entry MapLookup.image m ∧ OutsideFrames (r 2)
    MapLookup.entry MapLookup.image.size
  /-- The hash wrapper is mapped outside the frames. -/
  wrapper : Text.Mapped Hash8.entry Hash8.image m ∧ OutsideFrames (r 2) Hash8.entry Hash8.image.size
  /-- The hash trampoline is mapped outside the frames. -/
  thunk : Text.Mapped HashThunk.entry HashThunk.image m ∧
    OutsideFrames (r 2) HashThunk.entry HashThunk.image.size
  /-- The hash fallback is mapped outside the frames. -/
  fallback : Text.Mapped ByteHash.entry ByteHash.image m ∧
    OutsideFrames (r 2) ByteHash.entry ByteHash.image.size
  /-- The stack guard admits the lookup after the scanner has reserved 224 bytes. -/
  room : (readLE m (r 27 + 16) 8).toNat + 104 < (frame (r 2)).toNat
  /-- The live success-opcode map is nonnil and contains at least one key. -/
  nonempty : readLE m mapSlot 8 ≠ 0 ∧ readLE m (readLE m mapSlot 8) 8 ≠ 0
  /-- No goroutine is writing the map. -/
  idle : readLE m (readLE m mapSlot 8 + 34) 1 = 0
  /-- The byte hasher, function descriptor and fallback constant match the linked data. -/
  hashData : readLE m (mapType + 72) 8 = hashDescriptor ∧
    readLE m hashDescriptor 8 = Hash8.entry ∧ readLE m hashConstantAddr 8 = hashConstant
  /-- A single directory entry contains the selected table. -/
  directory : readLE m (readLE m mapSlot 8 + 24) 8 = 1 ∧
    readLE m (readLE m (readLE m mapSlot 8 + 16) 8) 8 = table
  /-- The table records the group stride and the groups backing pointer. -/
  groupData : readLE m (mapType + 80) 8 = ProbeData.groupSize ∧ readLE m (table + 16) 8 = groups
  /-- The group selected with the original seed and hash key contains the supplied controls. -/
  ctrl : readLE m (FirstProbe.group m table groups (opcodeHash m op)) 8 = control
  /-- The three control-word literals have their linked values. -/
  literals : readLE m ProbeData.onesAddr 8 = ProbeData.ones ∧
    readLE m ProbeData.negOnesAddr 8 = ProbeData.negOnes ∧
    readLE m ProbeData.highBitsAddr 8 = ProbeData.highBits
  /-- The map's live data lie outside all scanner and callee frames. -/
  safe : ∀ a n, (a, n) ∈ ranges m table groups op → OutsideFrames (r 2) a n
  /-- The key comparison uses the original mapped routine, descriptors, lane table and bytes. -/
  keys : FirstProbe.KeyView m (Constructor.frame (frame (r 2))) (r 10) (key m table groups op i) 416

/-- A read outside the scanner frames also lies outside the nested lookup and hash frames. -/
theorem lookupSafe {sp a : Word} {n : Nat} (safe : OutsideFrames sp a n) :
    MapLookup.OutsideHashFrames (frame sp) a n := by
  simpa [MapLookup.OutsideHashFrames, Constructor.frame, Hash8.frame, MapLookup.frame,
    BitVec.add_assoc] using safe.storeField 40 168 (by decide)

private theorem keySlotSafe (sp : Word) : MapLookup.OutsideHashFrames sp (sp + 47) 1 := by
  simpa [MapLookup.OutsideHashFrames, Hash8.frame, MapLookup.frame, BitVec.add_assoc] using
    DisjointRead.atOffsets sp (dst := -136) (src := 47) (width := 168) (count := 1) (by decide)

private theorem byteOfRead {m n : Memory} {a : Word}
    (h : readLE m a 1 = readLE n a 1) : m a = n a := by
  rw [readByte, readByte] at h
  simpa using congrArg (BitVec.truncate 8) h

private theorem dropInternal {α : Type} {x guard key : α} (left right : List α)
    (mem : x ∈ guard :: (left ++ key :: right)) (notGuard : x ≠ guard) (notKey : x ≠ key) :
    x ∈ left ++ right := by
  simpa only [List.mem_cons, List.mem_append, notGuard, notKey, false_or] using mem

private theorem moveQuery {α : Type} {x source query : α} (left right : List α)
    (mem : x ∈ left ++ query :: right) (outside : x ≠ query) : x ∈ left ++ source :: right := by
  simp only [List.mem_append, List.mem_cons, outside, false_or] at mem
  exact List.mem_append.mpr (mem.imp_right (List.mem_cons_of_mem source))

/-- At the first opcode call, the original directory and heap supply the lookup layout,
and the runtime selects the group determined by the opcode and original seed. -/
theorem layout (r x : Nat → Word) (m live : Memory) (op : UInt8) (tail : List UInt8)
    (table groups control : Word) (i : Fin 8) (t : FirstTokenInput r m op tail)
    (v : MapInput r m op table groups control i) (call : FirstMapCall r m op ⟨mapEntry, x, live⟩) :
    LookupEntry.Layout x live table groups control ∧
      LookupEntry.opcodeHash x live = opcodeHash m op ∧
      FirstProbe.group live table groups (LookupEntry.opcodeHash x live) =
        FirstProbe.group m table groups (opcodeHash m op) := by
  obtain ⟨_, link, sp, g, typ, owner, query, byte, _, _, _, _, _, _, _, keep⟩ := call
  dsimp only at link sp g typ owner query byte keep
  let ownerPtr := readLE m mapSlot 8
  have mapSafe : OutsideFrames (r 2) ownerPtr 35 := v.safe _ _ (by simp [ranges, ownerPtr])
  have read (a n) (mem : (a,n) ∈ ranges m table groups op) := keep _ _ (v.safe a n mem)
  have header (o width : Nat) (fits : o + width ≤ 35) :
      readLE live (ownerPtr + BitVec.ofNat 64 o) width =
        readLE m (ownerPtr + BitVec.ofNat 64 o) width := keep _ _ (mapSafe.field o width fits)
  have hashSafe : OutsideFrames (r 2) hashKey 16 := v.safe _ _ (by simp [ranges])
  have key0 : OutsideFrames (r 2) hashKey 8 := fun j hj => hashSafe j (by omega)
  have salt := keep _ _ (hashSafe.field 8 8 (by decide))
  have hash : LookupEntry.opcodeHash x live = opcodeHash m op := by
    unfold LookupEntry.opcodeHash opcodeHash
    rw [byte, owner, keep _ _ key0]
    exact congrArg₂ (ByteHash.hash op.toBitVec · (readLE m hashKey 8) ·)
      (header 8 8 (by decide)) salt
  have directory : readLE live (x 11 + 24) 8 = 1 := by
    rw [owner]; exact (header 24 8 (by decide)).trans v.directory.1
  have slot : LookupEntry.directorySlot x live = readLE m (ownerPtr + 16) 8 := by
    simp only [LookupEntry.directorySlot, Directory.index, directory, ↓reduceIte]
    rw [owner]
    simpa using header 16 8 (by decide)
  have selected : FirstProbe.group live table groups (LookupEntry.opcodeHash x live) =
      FirstProbe.group m table groups (opcodeHash m op) := by
    rw [hash]
    unfold FirstProbe.group FirstProbe.offset
    rw [read (table + 24) 8 (by simp [ranges])]
  have mapped {a : Word} {img : Array (BitVec 8)}
      (h : Text.Mapped a img m ∧ OutsideFrames (r 2) a img.size) :
      Text.Mapped a img live ∧ MapLookup.OutsideHashFrames (x 2) a img.size :=
    ⟨mappedOfReads keep h.1 h.2, sp ▸ lookupSafe h.2⟩
  refine ⟨⟨mapped v.lookup, mapped v.wrapper, mapped v.thunk, mapped v.fallback, ?_, ?_, typ,
    owner ▸ v.nonempty.1, ?_, ?_, (read _ _ (by simp [ranges])).trans v.hashData.1,
    (read _ _ (by simp [ranges])).trans v.hashData.2.1,
    (read _ _ (by simp [ranges])).trans v.hashData.2.2, directory ▸ (by decide), ?_,
    (read _ _ (by simp [ranges])).trans v.groupData.1, (read _ _ (by simp [ranges])).trans
      v.groupData.2, ?_, (read _ _ (by simp [ranges])).trans v.literals.1,
    (read _ _ (by simp [ranges])).trans v.literals.2.1,
    (read _ _ (by simp [ranges])).trans v.literals.2.2, ?_⟩, hash, selected⟩
  · rw [g, sp, keep _ _ t.guardSafe]
    exact v.room
  · rw [link]; decide
  · rw [owner]
    exact fun zero => v.nonempty.2 ((keep _ _ (fun j hj => mapSafe j (by omega))).symm.trans zero)
  · rw [owner]
    exact (header 34 1 (by decide)).trans v.idle
  · rw [slot]
    exact (read _ _ (by simp [ranges, ownerPtr])).trans v.directory.2
  · rw [selected]
    exact (read _ _ (by simp [ranges])).trans v.ctrl
  · intro a n ha
    simp only [LookupEntry.readRanges, g, owner, query, slot, selected] at ha
    rw [sp]
    let P (p : Word × Nat) := MapLookup.OutsideHashFrames (frame (r 2)) p.1 p.2
    by_cases guard : (a, n) = (r 27 + 16, 8)
    · exact (congrArg P guard).mpr (lookupSafe t.guardSafe)
    by_cases stackKey : (a, n) = (frame (r 2) + 47, 1)
    · exact (congrArg P stackKey).mpr (keySlotSafe _)
    apply lookupSafe (v.safe a n ?_)
    exact dropInternal ((ranges m table groups op).take 3) ((ranges m table groups op).drop 3)
      ha guard stackKey


/-- The lookup, hash, group and candidate spills preserve the word at the calling stack pointer. -/
theorem callerLink (x : Nat → Word) (m : Memory) (table groups hash control : Word)
    (i : Fin 8) :
    readLE (FirstProbe.hitMemory (LookupEntry.memory x m) (MapLookup.frame (x 2))
      table groups hash control i) (x 2) 8 = readLE m (x 2) 8 := by
  let f := MapLookup.frame (x 2)
  have origin : x 2 = f + 104 := by simp [f, MapLookup.frame, BitVec.add_assoc]
  have outside : DisjointRead f 104 (x 2) 8 := by
    rw [origin]
    have sep := DisjointRead.atOffsets f (dst := 0) (src := 104) (width := 104) (count := 8)
      (by decide)
    rwa [show f + 0 = f from BitVec.add_zero _] at sep
  rw [FirstProbe.read_hitMemory _ _ _ _ _ _ _ _ _ outside]
  have reads : readLE (LookupEntry.memory x m) (f + 104) 8 = readLE m (f + 104) 8 := by
    change readLE (store64 (store64 (store64 (store64 (store64 m f (x 1)) (f + 112) (x 10))
      (f + 120) (x 11)) (f + 128) (x 12)) (f + (-32)) (MapLookup.entry + 102)) (f + 104) 8 = _
    simp (disch := decide) only [DisjointRead.read_field]
    have sep := DisjointRead.atOffsets f (dst := 0) (src := 104) (width := 8) (count := 8)
      (by decide)
    rw [show f + 0 = f from BitVec.add_zero _] at sep
    exact sep.read_store ..
  exact origin ▸ reads

/-- The linked equality routine, lane table, descriptors and slot survive the scanner prefix,
and the query byte at its stack address lies outside the nested lookup frames. -/
theorem keysAtCall (r x : Nat → Word) (m live : Memory) (op : UInt8)
    (table groups control : Word) (i : Fin 8) (v : MapInput r m op table groups control i)
    (call : FirstMapCall r m op ⟨mapEntry, x, live⟩) :
    FirstProbe.KeyView live (Hash8.frame (MapLookup.frame (x 2))) (x 12) (key m table groups op i)
      168 := by
  obtain ⟨_, _, sp, _, _, _, query, _, _, _, _, _, _, _, _, keep⟩ := call
  dsimp only at sp query keep
  let k := key m table groups op i
  have read (a n) (ha : (a,n) ∈ FirstProbe.keyRanges (r 10) k) := keep _ _ (v.keys.safe a n ha)
  refine ⟨mappedOfReads keep v.keys.equalCode (v.keys.safe _ _ (by simp [FirstProbe.keyRanges])),
    mappedOfReads keep v.keys.table (v.keys.safe _ _ (by simp [FirstProbe.keyRanges])),
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.multiplier,
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.stride,
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.element,
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.flags,
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.keyType,
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.equalPtr,
    (read _ _ (by simp [FirstProbe.keyRanges])).trans v.keys.equalFn, ?_⟩
  intro a n ha
  rw [query] at ha
  rw [sp]
  by_cases stackKey : (a, n) = (frame (r 2) + 47, 1)
  · exact (congrArg (fun p : Word × Nat =>
      MapLookup.OutsideHashFrames (frame (r 2)) p.1 p.2) stackKey).mpr (keySlotSafe _)
  apply lookupSafe (v.keys.safe a n ?_)
  exact moveQuery ((FirstProbe.keyRanges (r 10) k).take 9)
    ((FirstProbe.keyRanges (r 10) k).drop 10) ha stackKey


/-- The linked scanner restores its caller and returns true for a leading OP_SUCCESSx
whose first matching table slot holds the actual opcode byte. The independent BIP342
scan finds that same opcode for any represented suffix. -/
theorem returns_true (r : Nat → Word) (m : Memory) (op : UInt8) (tail : List UInt8)
    (table groups control : Word) (i : Fin 8) (t : FirstTokenInput r m op tail)
    (v : MapInput r m op table groups control i)
    (tag : control.extractLsb' (8 * i.val) 8 = ((opcodeHash m op).truncate 7).zeroExtend 8)
    (earlier : ∀ j : Fin 8, j.val < i.val →
      control.extractLsb' (8 * j.val) 8 ≠ ((opcodeHash m op).truncate 7).zeroExtend 8)
    (storedByte : m (key m table groups op i) = op.toBitVec)
    (success : Script.isOpSuccess op = true) (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s => s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧
      s.regs 10 = 1 ∧ s.regs 27 = r 27 ∧ readLE s.mem (frame (r 2)) 8 = r 1 ∧
      Protects (r 2) m s.mem) ∧ Script.OpSuccessScan.scan (op :: tail) = .found := by
  refine ⟨?_, by rw [Script.OpSuccessScan.scan, ite_eq_left success]⟩
  obtain ⟨⟨pc, x, live⟩, prefixSteps, call⟩ := calls_map_with_first_token r m op tail t
  have pcEq : pc = mapEntry := call.1
  subst pc
  apply Finishes.prepend prefixSteps
  obtain ⟨shape, hash, selected⟩ := layout r x m live op tail table groups control i t v call
  have keys := keysAtCall r x m live op table groups control i v call
  obtain ⟨_, link, sp, g, _, _, _, byte, saved, _, _, _, _, _, _, keep⟩ := call
  dsimp only at link sp g byte saved keep
  have equal : live (x 12) = live (key m table groups op i) := by
    rw [byte, byteOfRead (keep _ _ (v.keys.safe _ _ (by simp [FirstProbe.keyRanges]))), storedByte]
  obtain ⟨_, ⟨pc, y, out⟩, mapPath, _, ret, pcEq, _, spEq, gEq, _, flag, memEq, after⟩ :=
    LookupReturn.first_group_hit x live table groups control i shape
      (by rw [selected]; exact keys) (hash ▸ tag) (hash ▸ earlier)
      (by rw [selected]; exact equal)
  dsimp only at pcEq spEq gEq flag memEq after
  rw [link] at pcEq
  subst pc
  apply Finishes.prepend (mapPath.tail ret)
  have ra : readLE out (frame (r 2)) 8 = r 1 := by
    rw [memEq, ← sp, callerLink]
    exact sp ▸ saved
  have protectedRead : Protects (r 2) m out := fun a n safe =>
    (after a n (sp ▸ lookupSafe safe)).trans (keep a n safe)
  obtain ⟨before, state, steps, fetched, retired, pc, link, stack, yes, keptG, mem⟩ :=
    returns_true_after_lookup y out (r 2) (r 1) (mappedOfReads protectedRead t.scan.1 t.scan.2)
      (spEq.trans sp) ra aligned (by rw [flag]; decide)
  exact ⟨before, state, steps, fetched, retired, pc, link, stack, yes,
    keptG.trans (gEq.trans g), mem ▸ ra, mem ▸ protectedRead⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.OneHit
