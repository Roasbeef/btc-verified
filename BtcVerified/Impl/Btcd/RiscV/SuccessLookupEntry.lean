import BtcVerified.Impl.Btcd.RiscV.SuccessMapHashReturn
import BtcVerified.Impl.Btcd.RiscV.SuccessFirstProbe

/-!
  # Entry memory for the ordinary success-opcode lookup

  The caller supplies the map, key and type in the Go register ABI. The hash
  and directory use live heap data in the same memory as their stack writes.

  Checked claims:
  * The five words written before the probe preserve every external byte.
  * The frame stores the caller's link, map type, map pointer and query pointer.
  * The linked hash reaches the first probe with a directory and group view
    derived from the lookup's entry memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupEntry

/-- The opcode hash uses the entry key byte, live map seed and process words. -/
def opcodeHash (r : Nat → Word) (m : Memory) : Word :=
  ByteHash.hash (m (r 12)) (readLE m (r 11 + 8) 8) (readLE m hashKey 8) (readLE m (hashKey + 8) 8)

/-- The lookup saves its link and three arguments, and the hash wrapper saves its own link. -/
def memory (r : Nat → Word) (m : Memory) : Memory :=
  store64 (MapLookup.hashMemory r m) (Hash8.frame (MapLookup.frame (r 2))) (MapLookup.entry + 102)

/-- The selected directory slot is addressed by the high bits of the entry hash. -/
def directorySlot (r : Nat → Word) (m : Memory) : Word :=
  readLE m (r 11 + 16) 8 + (Directory.index m (r 11) (opcodeHash r m) <<< 3)

/-- The byte ranges used by the linked hash and ordinary first group probe. -/
def readRanges (r : Nat → Word) (m : Memory) (table groups : Word) : List (Word × Nat) :=
  [(r 27 + 16, 8), (r 11, 35), (mapType + 72, 8), (hashDescriptor, 8), (r 12, 1),
    (hashKey, 16), (hashConstantAddr, 8), (directorySlot r m, 8), (table + 24, 8),
    (mapType + 80, 8), (table + 16, 8), (FirstProbe.group m table groups (opcodeHash r m), 8),
    (ProbeData.onesAddr, 8), (ProbeData.negOnesAddr, 8), (ProbeData.highBitsAddr, 8)]

/-- The sufficient-stack call uses an idle nonempty map, an ordinary directory
and a selected table and group whose bytes lie outside its stack writes. -/
structure Layout (r : Nat → Word) (m : Memory) (table groups control : Word) : Prop where
  /-- The lookup instructions are mapped outside its stack writes. -/
  lookup : Text.Mapped MapLookup.entry MapLookup.image m ∧
    MapLookup.OutsideHashFrames (r 2) MapLookup.entry MapLookup.image.size
  /-- The byte-hash wrapper is mapped outside these writes. -/
  wrapper : Text.Mapped Hash8.entry Hash8.image m ∧
    MapLookup.OutsideHashFrames (r 2) Hash8.entry Hash8.image.size
  /-- The hash ABI thunk is mapped outside these writes. -/
  thunk : Text.Mapped HashThunk.entry HashThunk.image m ∧
    MapLookup.OutsideHashFrames (r 2) HashThunk.entry HashThunk.image.size
  /-- The hash fallback is mapped outside these writes. -/
  fallback : Text.Mapped ByteHash.entry ByteHash.image m ∧
    MapLookup.OutsideHashFrames (r 2) ByteHash.entry ByteHash.image.size
  /-- The goroutine guard leaves room for the lookup and hash calls. -/
  room : (readLE m (r 27 + 16) 8).toNat + 104 < (r 2).toNat
  /-- The caller's return address is halfword aligned. -/
  aligned : r 1 &&& ~~~1 = r 1
  /-- The caller supplies the success-opcode map type. -/
  typ : r 10 = mapType
  /-- The caller passes a nonnil map. -/
  nonnull : r 11 ≠ 0
  /-- The represented map has at least one live entry. -/
  used : readLE m (r 11) 8 ≠ 0
  /-- The map has no write in progress. -/
  idle : readLE m (r 11 + 34) 1 = 0
  /-- The linked map type contains the byte hasher descriptor. -/
  desc : readLE m (mapType + 72) 8 = hashDescriptor
  /-- The descriptor names the linked byte hash routine. -/
  target : readLE m hashDescriptor 8 = Hash8.entry
  /-- The hash fallback's mixing constant is mapped. -/
  constant : readLE m hashConstantAddr 8 = hashConstant
  /-- The directory has positive length. -/
  ordinary : readLE m (r 11 + 24) 8 ≠ 0
  /-- The selected directory slot contains the table pointer. -/
  selected : readLE m (directorySlot r m) 8 = table
  /-- The map type contains the group stride. -/
  stride : readLE m (mapType + 80) 8 = ProbeData.groupSize
  /-- The table names its group array. -/
  dataPtr : readLE m (table + 16) 8 = groups
  /-- The selected group starts with the represented control bytes. -/
  ctrl : readLE m (FirstProbe.group m table groups (opcodeHash r m)) 8 = control
  /-- The repeated unit bytes are mapped at their linked address. -/
  ones : readLE m ProbeData.onesAddr 8 = ProbeData.ones
  /-- The negative unit bytes are mapped at their linked address. -/
  negOnes : readLE m ProbeData.negOnesAddr 8 = ProbeData.negOnes
  /-- The high lane bits are mapped at their linked address. -/
  high : readLE m ProbeData.highBitsAddr 8 = ProbeData.highBits
  /-- The data ranges lie outside the hash and lookup frames and argument slots. -/
  safe : ∀ a n, (a, n) ∈ readRanges r m table groups → MapLookup.OutsideHashFrames (r 2) a n

private theorem lookupSafe {sp a : Word} {n : Nat} (h : MapLookup.OutsideHashFrames sp a n) :
    DisjointRead (MapLookup.frame sp) 136 a n := by
  simpa [Hash8.frame, BitVec.add_assoc] using h.storeField 32 136 (by decide)

/-- Every byte range outside the combined frames is outside the probe's 104-byte frame. -/
theorem probeSafe {sp a : Word} {n : Nat} (h : MapLookup.OutsideHashFrames sp a n) :
    DisjointRead (MapLookup.frame sp) 104 a n :=
  fun j hj => Nat.le_trans (by decide : 104 ≤ 136) (lookupSafe h j hj)

/-- Every read outside the hash and lookup stack area retains its entry value. -/
theorem read_memory (r : Nat → Word) (m : Memory) (a : Word) (n : Nat)
    (h : MapLookup.OutsideHashFrames (r 2) a n) : readLE (memory r m) a n = readLE m a n :=
  (DisjointRead.read_store (size := 8) (fun j hj => Nat.le_trans (by decide) (h j hj)) _ _).trans
    (MapLookup.read_hashMemory r m a n (lookupSafe h))

/-- The hash call leaves any image outside the combined frames mapped. -/
theorem mapped_memory {a : Word} {img : Array (BitVec 8)} (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped a img m) (h : MapLookup.OutsideHashFrames (r 2) a img.size) :
    Text.Mapped a img (memory r m) := by
  intro j hj
  have read := read_memory r m _ 1 (h.field j 1 (by omega))
  rw [readByte, readByte] at read
  exact (by simpa using congrArg (BitVec.truncate 8) read :
    memory r m (a + BitVec.ofNat 64 j) = m (a + BitVec.ofNat 64 j)).trans (mapped j hj)

/-- The return address and all three saved arguments still occupy their lookup
frame slots after the byte hash has returned. -/
theorem saved_arguments (r : Nat → Word) (m : Memory) :
    let sp := MapLookup.frame (r 2)
    readLE (memory r m) sp 8 = r 1 ∧ readLE (memory r m) (sp + 112) 8 = r 10 ∧
    readLE (memory r m) (sp + 120) 8 = r 11 ∧ readLE (memory r m) (sp + 128) 8 = r 12 := by
  let sp := MapLookup.frame (r 2)
  let f := store64 (store64 (store64 (store64 m (sp + 0) (r 1)) (sp + 112) (r 10))
    (sp + 120) (r 11)) (sp + 128) (r 12)
  let out := store64 f (sp + (-32)) (MapLookup.entry + 102)
  have reads : readLE out (sp + 0) 8 = r 1 ∧ readLE out (sp + 112) 8 = r 10 ∧
      readLE out (sp + 120) 8 = r 11 ∧ readLE out (sp + 128) 8 = r 12 := by
    simp (disch := decide) only [out, f, DisjointRead.read_field, readLE_store64, and_self]
  simpa only [out, f, show sp + (0 : Word) = sp from BitVec.add_zero _, sp] using! reads

/-- The five stack writes preserve the group selected by the entry hash and table mask. -/
theorem group_memory (r : Nat → Word) (m : Memory) (table groups control : Word)
    (v : Layout r m table groups control) :
    FirstProbe.group (memory r m) table groups (opcodeHash r m) =
      FirstProbe.group m table groups (opcodeHash r m) := by
  unfold FirstProbe.group FirstProbe.offset
  rw [read_memory r m _ _ (v.safe _ _ (by simp [readRanges]))]

private theorem view (r : Nat → Word) (m : Memory) (table groups control : Word)
    (v : Layout r m table groups control) :
    FirstProbe.View (memory r m) (MapLookup.frame (r 2)) (opcodeHash r m) (r 11) table groups
      control := by
  let owner := r 11
  let out := memory r m
  let hash := opcodeHash r m
  have saved := saved_arguments r m
  have read (a n) (mem : (a, n) ∈ readRanges r m table groups) :
      readLE out a n = readLE m a n := read_memory r m a n (v.safe a n mem)
  have mapSafe : MapLookup.OutsideHashFrames (r 2) owner 35 :=
    v.safe _ _ (by simp [readRanges, owner])
  have length := read_memory r m _ _ (mapSafe.field 24 8 (by decide))
  have shift := read_memory r m _ _ (mapSafe.field 33 1 (by decide))
  have directory := read_memory r m _ _ (mapSafe.field 16 8 (by decide))
  change readLE out (owner + 24) 8 = readLE m (owner + 24) 8 at length
  change readLE out (owner + 33) 1 = readLE m (owner + 33) 1 at shift
  change readLE out (owner + 16) 8 = readLE m (owner + 16) 8 at directory
  have indexEq : Directory.index out owner hash = Directory.index m owner hash := by
    unfold Directory.index
    rw [length, shift]
  have groupEq := group_memory r m table groups control v
  refine ⟨mapped_memory r m v.lookup.1 v.lookup.2, saved.2.2.1, ?_, ?_, saved.2.1.trans v.typ,
    (read _ _ (by simp [readRanges])).trans v.stride,
    (read _ _ (by simp [readRanges])).trans v.dataPtr, ?_,
    (read _ _ (by simp [readRanges])).trans v.ones,
    (read _ _ (by simp [readRanges])).trans v.negOnes,
    (read _ _ (by simp [readRanges])).trans v.high, probeSafe v.lookup.2, ?_⟩
  · exact fun zero => v.ordinary (length.symm.trans zero)
  · have addr : readLE out (owner + 16) 8 + (Directory.index out owner hash <<< 3) =
        directorySlot r m := by
      change _ = readLE m (owner + 16) 8 + (Directory.index m owner hash <<< 3)
      rw [directory, indexEq]
    exact (congrArg (fun a => readLE out a 8) addr).trans
      ((read (directorySlot r m) 8 (by simp [readRanges])).trans v.selected)
  · rw [groupEq]
    exact (read _ _ (by simp [readRanges])).trans v.ctrl
  · intro a ha
    rw [groupEq] at ha
    exact probeSafe (v.safe a 8 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h | h | h | h | h <;> subst a <;> simp [readRanges]))

/-- The original lookup entry reaches its first probe with the computed hash,
the saved caller stack and a directory view derived from the entry mapping. -/
theorem reaches_probe (r : Nat → Word) (m : Memory) (table groups control : Word)
    (v : Layout r m table groups control) :
    Arrives ⟨MapLookup.entry, r, m⟩ (fun s => s.pc = MapLookup.entry + 102 ∧
      s.regs 2 = MapLookup.frame (r 2) ∧ s.regs 27 = r 27 ∧ s.regs 10 = opcodeHash r m ∧
      s.mem = memory r m ∧ FirstProbe.View s.mem (s.regs 2) (s.regs 10) (r 11) table groups
        control) := by
  obtain ⟨s, steps, pc, _, sp, g, hash, mem⟩ :=
    MapLookup.hashes_opcode_before_probe r m v.lookup v.wrapper v.thunk v.fallback v.room
      (v.safe _ _ (by simp [readRanges])) v.typ v.nonnull v.used v.idle
      (v.safe _ _ (by simp [readRanges])) v.desc (v.safe _ _ (by simp [readRanges]))
      v.target (v.safe _ _ (by simp [readRanges])) (v.safe _ _ (by simp [readRanges]))
      (v.safe _ _ (by simp [readRanges])) v.constant (v.safe _ _ (by simp [readRanges]))
  change s.regs 10 = opcodeHash r m at hash
  change s.mem = memory r m at mem
  refine ⟨s, steps, pc, sp, g, hash, mem, ?_⟩
  rw [sp, hash, mem]
  exact view r m table groups control v

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupEntry
