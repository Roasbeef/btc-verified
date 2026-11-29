import BtcVerified.Impl.Btcd.RiscV.TokenizerDirectPublishPrefix
import BtcVerified.Script.Token

/-!
  # Returning from a concrete direct push

  This leaf composes the linked direct-push blocks for `02 aa bb` when Go's
  write barrier is disabled. The intermediate heap premises describe the
  instruction mapping, record-width read, flag and saved return after the
  specified preceding stores. They are representation obligations for the
  caller; none asserts a machine verdict.

  Checked claims:
  * From the represented width branch, the linked tokenizer returns true
    after writing cursor three, the opcode record and the two-byte payload
    slice, with the exact final memory and restored stack.
  * The independent token reader parses the same three literal bytes as one
    push of `aa bb`, with no remaining bytes.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 65536

/-- Memory after the disabled direct push publishes its record and payload
length and capacity. -/
def directPushTwoLengthMemory (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 (store64 (directPayloadMemory r m)
    (r 10 + 40) (OpcodeTable.record 2)) (r 10 + 56) 2) (r 10 + 64) 2

/-- Memory after the disabled direct push publishes the payload pointer. -/
def directPushTwoResultMemory (r : Nat → Word) (m : Memory) (data : Word) : Memory :=
  store64 (directPushTwoLengthMemory r m) (r 10 + 48) (data + 1)

/-- The represented handoff facts needed to compose the existing local
instruction theorems. -/
structure DirectPushTwoInput (r : Nat → Word) (m : Memory) (data ra : Word) : Prop where
  /-- The original direct-push instructions are mapped. -/
  code : Text.Mapped entry image m
  /-- The frame stores do not overwrite instructions. -/
  frameCode : DisjointRead (r 2) 184 entry image.size
  /-- The frame does not overlap the tokenizer capacity word. -/
  frameCapacity : DisjointRead (r 2) 184 (r 10 + 16) 8
  /-- The cursor store does not overwrite instructions. -/
  cursorCode : DisjointRead (r 10 + 28) 4 entry image.size
  /-- The tokenizer has three bytes available in its backing slice. -/
  capacity : readLE m (r 10 + 16) 8 = 3
  /-- The script begins with a direct push of two bytes. -/
  opcode : readLE m data 1 = 0x02
  /-- The first payload byte is `aa`. -/
  first : readLE m (data + 1) 1 = 0xaa
  /-- The second payload byte is `bb`. -/
  second : readLE m (data + 2) 1 = 0xbb
  /-- The disabled write-barrier flag is readable after cursor publication. -/
  cursorFlag : readLE (directPayloadMemory r m) directBarrierFlag 4 = 0
  /-- The opcode and slice-header stores do not overwrite instructions. -/
  fieldCode : DisjointRead (r 10 + 40) 32 entry image.size
  /-- Publishing the opcode pointer does not alter the record-width word. -/
  recordSafe : DisjointRead (r 10 + 40) 8 (OpcodeTable.record 2 + 24) 8
  /-- The linked record still specifies width three after cursor publication. -/
  recordWidth : readLE (directPayloadMemory r m) (OpcodeTable.record 2 + 24) 8 = 3
  /-- The write barrier remains disabled after record and length publication. -/
  lengthFlag : readLE (directPushTwoLengthMemory r m) directBarrierFlag 4 = 0
  /-- The saved caller address survives all tokenizer stores. -/
  savedReturn : readLE (directPushTwoResultMemory r m data) (r 2) 8 = ra
  /-- The caller address is a valid aligned return target. -/
  returnAligned : ra &&& ~~~1 = ra

/-- Under the represented handoff facts, the concrete disabled direct push
returns true, restores the caller stack and PC, and leaves exactly the stated
cursor, opcode-record and payload-slice stores. -/
theorem directPushTwo_finishes (r : Nat → Word) (m : Memory) (data ra : Word)
    (s : State) (width : AtWidthBranch r m data 0 3 2 s)
    (h : DirectPushTwoInput r m data ra) :
    Finishes s (fun t =>
      t.pc = ra ∧ t.regs 10 = 1 ∧ t.regs 2 = r 2 + 168 ∧
      t.mem = directPushTwoResultMemory r m data) := by
  let cursorRegs := put
    (put (put (put (put (put s.regs 13 3) 11 1) 14 0) 9 data) 7 3) 6 3
  obtain ⟨b, pathToBarrier, bMem, bChoice⟩ :=
    directPushTwo_reaches_barrier_choice r m data s width h.code h.frameCode
      h.frameCapacity h.cursorCode h.capacity h.opcode h.first h.second
  have disabled : readLE (directPayloadMemory r m) directBarrierFlag 4 = 0 := h.cursorFlag
  rw [ite_eq_left disabled] at bChoice
  obtain ⟨bPC, b6, bKeep⟩ := bChoice
  obtain ⟨_, _, h5, _, _, _, _, _, _, keep⟩ := width
  have s10 : s.regs 10 = r 10 := keep 10 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have s2 : s.regs 2 = r 2 := keep 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have b10 : b.regs 10 = r 10 := by
    rw [bKeep 10 (by decide)]
    simp [put_apply, s10]
  have b9 : b.regs 9 = data := by
    rw [bKeep 9 (by decide)]
    simp [put_apply]
  have b5 : b.regs 5 = OpcodeTable.record 2 := by
    rw [bKeep 5 (by decide)]
    simpa [cursorRegs, put_apply] using h5
  have b13 : b.regs 13 = 3 := by
    rw [bKeep 13 (by decide)]
    simp [put_apply]
  have b2 : b.regs 2 = r 2 := by
    rw [bKeep 2 (by decide)]
    simp [put_apply, s2]
  have mappedAfterFrame :=
    (h.code.afterStore 8 (r 10) (h.frameCode.storeField 176 8 (by decide))).afterStore
      8 (OpcodeTable.record 2) (h.frameCode.storeField 72 8 (by decide))
  have mappedAfterCursor : Text.Mapped entry image (directPayloadMemory r m) :=
    mappedAfterFrame.afterStore 4 3 h.cursorCode
  have bMapped : Text.Mapped entry image b.mem := by rw [bMem]; exact mappedAfterCursor
  have bWidth : readLE b.mem (OpcodeTable.record 2 + 24) 8 = 3 := by
    rw [bMem]; exact h.recordWidth
  obtain ⟨c, bToC, cPC, cMem, cRegs⟩ :=
    directPushTwo_publishes_length b.regs b.mem bMapped (by rw [b10]; exact h.fieldCode)
      (by rw [b10]; exact h.recordSafe) b5 bWidth b13
  have cMemExact : c.mem = directPushTwoLengthMemory r m := by
    rw [cMem, bMem]
    simp [directPublishPrefixMemory, directPushTwoLengthMemory, b10, b5]
  have c10 : c.regs 10 = r 10 := by simp [cRegs, put_apply, b10]
  have c9 : c.regs 9 = data := by simp [cRegs, put_apply, b9]
  have mappedAfterLengthRaw :=
    ((mappedAfterCursor.afterStore 8 (OpcodeTable.record 2)
      (h.fieldCode.storeField 0 8 (by decide))).afterStore 8 2
      (h.fieldCode.storeField 16 8 (by decide))).afterStore 8 2
      (h.fieldCode.storeField 24 8 (by decide))
  have mappedAfterLength : Text.Mapped entry image (directPushTwoLengthMemory r m) := by
    simpa [directPushTwoLengthMemory, BitVec.add_assoc] using mappedAfterLengthRaw
  have cMapped : Text.Mapped entry image c.mem := by rw [cMemExact]; exact mappedAfterLength
  have cFlag : readLE c.mem directBarrierFlag 4 = 0 := by
    rw [cMemExact]; exact h.lengthFlag
  obtain ⟨d, cToD, dPC, dMem, dRegs⟩ :=
    directPushTwo_publishes_pointer c.regs c.mem cMapped cFlag
  have dMemExact : d.mem = directPushTwoResultMemory r m data := by
    rw [dMem, cMemExact]
    simp [directPublishPointerMemory, directPushTwoResultMemory, c10, c9]
  have mappedAfterPointerRaw :=
    mappedAfterLength.afterStore 8 (data + 1) (h.fieldCode.storeField 8 8 (by decide))
  have mappedAfterPointer : Text.Mapped entry image (directPushTwoResultMemory r m data) := by
    simpa [directPushTwoResultMemory, BitVec.add_assoc] using mappedAfterPointerRaw
  have dMapped : Text.Mapped entry image d.mem := by rw [dMemExact]; exact mappedAfterPointer
  have dSaved : readLE d.mem (d.regs 2) 8 = ra := by
    rw [dMemExact, dRegs, cRegs]
    simpa [put_apply, b2] using h.savedReturn
  obtain ⟨before, after, dToBefore, retBytes, lastStep, returned⟩ :=
    directPushTwo_success_return d.regs d.mem dMapped ra dSaved h.returnAligned
  have pathBC : Reaches b c := by
    change Reaches ⟨b.pc, b.regs, b.mem⟩ c
    rw [bPC]
    exact bToC
  have pathCD : Reaches c d := by
    change Reaches ⟨c.pc, c.regs, c.mem⟩ d
    rw [cPC]
    exact cToD
  have pathDBefore : Reaches d before := by
    change Reaches ⟨d.pc, d.regs, d.mem⟩ before
    rw [dPC]
    exact dToBefore
  refine ⟨before, after, pathToBarrier.trans (pathBC.trans (pathCD.trans pathDBefore)),
    retBytes, lastStep, ?_⟩
  obtain ⟨afterPC, afterMem, afterRegs⟩ := returned
  refine ⟨afterPC, ?_, ?_, ?_⟩
  · rw [afterRegs]
    simp [put_apply]
  · rw [afterRegs, dRegs, cRegs]
    simp [put_apply, b2]
  · exact afterMem.trans dMemExact

/-- The independent token reader parses `02 aa bb` as a two-byte push with
no unparsed suffix. -/
theorem directPushTwo_independent_read :
    BtcVerified.Script.Token.read 0x02 [0xaa, 0xbb] =
      some (⟨0x02, [0xaa, 0xbb]⟩, []) := by decide

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
