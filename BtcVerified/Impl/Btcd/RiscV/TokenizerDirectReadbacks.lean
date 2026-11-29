import BtcVerified.Impl.Btcd.RiscV.TokenizerDirectComplete
import Std.Tactic.BVDecide

/-!
  # Entry reads for a concrete direct push

  This leaf replaces the four post-store readback premises of the linked
  `02 aa bb` disabled-barrier path with entry values and separation of the
  intervening stores. The caller still supplies the represented width branch
  and the instruction mapping.

  Checked claims:
  * The entry flag, record width and saved return value survive the direct-push
    stores when their read ranges are disjoint from those stores.
  * These entry conditions suffice for the existing linked return theorem.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 65536

/-- Entry values and separation conditions for the linked two-byte direct push. -/
structure DirectPushTwoEntry (r : Nat → Word) (m : Memory) (data ra : Word) : Prop where
  /-- The linked instructions are mapped in entry memory. -/
  code : Text.Mapped entry image m
  /-- Frame stores leave instructions intact. -/
  frameCode : DisjointRead (r 2) 184 entry image.size
  /-- Frame stores leave the tokenizer capacity intact. -/
  frameCapacity : DisjointRead (r 2) 184 (r 10 + 16) 8
  /-- Cursor publication leaves instructions intact. -/
  cursorCode : DisjointRead (r 10 + 28) 4 entry image.size
  /-- The backing slice holds the three script bytes. -/
  capacity : readLE m (r 10 + 16) 8 = 3
  /-- The opcode byte is a two-byte direct push. -/
  opcode : readLE m data 1 = 0x02
  /-- The first pushed byte is `aa`. -/
  first : readLE m (data + 1) 1 = 0xaa
  /-- The second pushed byte is `bb`. -/
  second : readLE m (data + 2) 1 = 0xbb
  /-- Publication stores leave instructions intact. -/
  fieldCode : DisjointRead (r 10 + 40) 32 entry image.size
  /-- The opcode pointer store leaves its record width intact. -/
  recordSafe : DisjointRead (r 10 + 40) 8 (OpcodeTable.record 2 + 24) 8
  /-- The return target is aligned for the linked `jalr`. -/
  returnAligned : ra &&& ~~~1 = ra
  /-- The Go write barrier is disabled at entry. -/
  barrierZero : readLE m directBarrierFlag 4 = 0
  /-- The pinned opcode record has width three at entry. -/
  widthThree : readLE m (OpcodeTable.record 2 + 24) 8 = 3
  /-- The caller return word is saved at the tokenizer's stack slot at entry. -/
  returnWord : readLE m (r 2) 8 = ra
  /-- Frame stores do not touch the write-barrier flag. -/
  frameFlag : DisjointRead (r 2) 184 directBarrierFlag 4
  /-- Cursor publication does not touch the write-barrier flag. -/
  cursorFlagSafe : DisjointRead (r 10 + 28) 4 directBarrierFlag 4
  /-- Record and payload publication do not touch the write-barrier flag. -/
  fieldsFlag : DisjointRead (r 10 + 40) 32 directBarrierFlag 4
  /-- Frame stores do not touch the opcode record width. -/
  frameWidth : DisjointRead (r 2) 184 (OpcodeTable.record 2 + 24) 8
  /-- Cursor publication does not touch the opcode record width. -/
  cursorWidth : DisjointRead (r 10 + 28) 4 (OpcodeTable.record 2 + 24) 8
  /-- The tokenizer stack word and the cursor store do not overlap. -/
  savedCursor : DisjointRead (r 10 + 28) 4 (r 2) 8
  /-- The tokenizer stack word and the publication stores do not overlap. -/
  savedFields : DisjointRead (r 10 + 40) 32 (r 2) 8

/-- The entry flag remains zero after the frame and cursor stores. -/
theorem DirectPushTwoEntry.cursorFlag (h : DirectPushTwoEntry r m data ra) :
    readLE (directPayloadMemory r m) directBarrierFlag 4 = 0 := by
  unfold directPayloadMemory directPushPrefixMemory
  rw [h.cursorFlagSafe.read_store,
    show r 2 + 72 = r 2 + BitVec.ofNat 64 72 by rfl,
    (h.frameFlag.storeField 72 8 (by decide)).read_store,
    show r 2 + 176 = r 2 + BitVec.ofNat 64 176 by rfl,
    (h.frameFlag.storeField 176 8 (by decide)).read_store, h.barrierZero]

/-- The pinned opcode record retains width three through cursor publication. -/
theorem DirectPushTwoEntry.recordWidth (h : DirectPushTwoEntry r m data ra) :
    readLE (directPayloadMemory r m) (OpcodeTable.record 2 + 24) 8 = 3 := by
  unfold directPayloadMemory directPushPrefixMemory
  rw [h.cursorWidth.read_store,
    show r 2 + 72 = r 2 + BitVec.ofNat 64 72 by rfl,
    (h.frameWidth.storeField 72 8 (by decide)).read_store,
    show r 2 + 176 = r 2 + BitVec.ofNat 64 176 by rfl,
    (h.frameWidth.storeField 176 8 (by decide)).read_store, h.widthThree]

/-- The disabled flag remains zero after the record and payload length stores. -/
theorem DirectPushTwoEntry.lengthFlag (h : DirectPushTwoEntry r m data ra) :
    readLE (directPushTwoLengthMemory r m) directBarrierFlag 4 = 0 := by
  unfold directPushTwoLengthMemory
  rw [show r 10 + 64 = r 10 + 40 + BitVec.ofNat 64 24 by bv_decide,
    (h.fieldsFlag.storeField 24 8 (by decide)).read_store,
    show r 10 + 56 = r 10 + 40 + BitVec.ofNat 64 16 by bv_decide,
    (h.fieldsFlag.storeField 16 8 (by decide)).read_store,
    show r 10 + 40 = r 10 + 40 + BitVec.ofNat 64 0 by simp,
    (h.fieldsFlag.storeField 0 8 (by decide)).read_store, h.cursorFlag]

/-- The saved return word survives the frame, cursor and publication stores. -/
theorem DirectPushTwoEntry.savedReturn (h : DirectPushTwoEntry r m data ra) :
    readLE (directPushTwoResultMemory r m data) (r 2) 8 = ra := by
  have frameFirst : DisjointRead (r 2 + 176) 8 (r 2) 8 := by
    suffices apart : DisjointRead (r 2 + 176) 8 (r 2 + 0) 8 by
      simpa using apart
    apply DisjointRead.atOffsets (r 2) (dst := 176) (src := 0)
    intro i
    have hi : i.val < 8 := i.isLt
    interval_cases i.val <;> decide
  have frameSecond : DisjointRead (r 2 + 72) 8 (r 2) 8 := by
    suffices apart : DisjointRead (r 2 + 72) 8 (r 2 + 0) 8 by
      simpa using apart
    apply DisjointRead.atOffsets (r 2) (dst := 72) (src := 0)
    intro i
    have hi : i.val < 8 := i.isLt
    interval_cases i.val <;> decide
  unfold directPushTwoResultMemory directPushTwoLengthMemory directPayloadMemory
    directPushPrefixMemory
  rw [show r 10 + 48 = r 10 + 40 + BitVec.ofNat 64 8 by bv_decide,
    (h.savedFields.storeField 8 8 (by decide)).read_store,
    show r 10 + 64 = r 10 + 40 + BitVec.ofNat 64 24 by bv_decide,
    (h.savedFields.storeField 24 8 (by decide)).read_store,
    show r 10 + 56 = r 10 + 40 + BitVec.ofNat 64 16 by bv_decide,
    (h.savedFields.storeField 16 8 (by decide)).read_store,
    show r 10 + 40 = r 10 + 40 + BitVec.ofNat 64 0 by simp,
    (h.savedFields.storeField 0 8 (by decide)).read_store,
    h.savedCursor.read_store, frameSecond.read_store,
    frameFirst.read_store, h.returnWord]

/-- Entry values and separation give every handoff premise of the linked
two-byte direct-push return theorem. -/
theorem DirectPushTwoEntry.toInput (h : DirectPushTwoEntry r m data ra) :
    DirectPushTwoInput r m data ra where
  code := h.code
  frameCode := h.frameCode
  frameCapacity := h.frameCapacity
  cursorCode := h.cursorCode
  capacity := h.capacity
  opcode := h.opcode
  first := h.first
  second := h.second
  cursorFlag := h.cursorFlag
  fieldCode := h.fieldCode
  recordSafe := h.recordSafe
  recordWidth := h.recordWidth
  lengthFlag := h.lengthFlag
  savedReturn := h.savedReturn
  returnAligned := h.returnAligned

/-- From entry values and separation, the linked `02 aa bb` disabled-barrier
path returns true with its cursor, opcode record and payload slice published. -/
theorem directPushTwo_finishes_from_entry (r : Nat → Word) (m : Memory) (data ra : Word)
    (s : State) (width : AtWidthBranch r m data 0 3 2 s)
    (h : DirectPushTwoEntry r m data ra) :
    Finishes s (fun t =>
      t.pc = ra ∧ t.regs 10 = 1 ∧ t.regs 2 = r 2 + 168 ∧
      t.mem = directPushTwoResultMemory r m data) :=
  directPushTwo_finishes r m data ra s width h.toInput

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
