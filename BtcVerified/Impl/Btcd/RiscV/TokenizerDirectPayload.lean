import BtcVerified.Impl.Btcd.RiscV.TokenizerDirectPush

/-!
  # Publishing the linked direct-push cursor

  After the payload bound succeeds, the linked tokenizer advances its cursor by
  the opcode and two payload bytes. This leaf stops immediately after that store,
  before loading or testing the Go write-barrier state.

  Checked claims:
  * For the concrete script `02 aa bb`, the linked direct-push continuation stores
    cursor three and otherwise retains the preceding exact memory and registers.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 8192

/-- The concrete two-byte direct push after publishing its next cursor. -/
def directPayloadMemory (r : Nat → Word) (m : Memory) : Memory :=
  storeLE 4 (directPushPrefixMemory r m) (r 10 + 28) 3

private theorem payloadBound_stores_cursor (r : Nat → Word) (m : Memory)
    (s : State) (pc : s.pc = entry + 238) (mem : s.mem = directPushPrefixMemory r m)
    (h6 : s.regs 6 = 0) (h10 : s.regs 10 = r 10) (h12 : s.regs 12 = 3)
    (mapped : Text.Mapped entry image (directPushPrefixMemory r m))
    (cursorCode : DisjointRead (r 10 + 28) 4 entry image.size) :
    Arrives s (fun t =>
      t.pc = entry + 244 ∧ t.mem = directPayloadMemory r m ∧
      t.regs = put s.regs 6 3) := by
  rcases s with ⟨pcNow, regs, memory⟩
  change pcNow = _ at pc
  subst pcNow
  change memory = _ at mem
  subst memory
  simp only at h6 h10 h12
  have nextMapped := mapped.afterStore 4 3 cursorCode
  token_step 238 2 (.add 6 6 12)
  rw [h6, h12]
  token_step 240 4 (.sw 10 6 28)
  rw [h10]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- For `02 aa bb`, the linked direct-push path reaches the state immediately
after storing cursor three and before observing the write-barrier state. -/
theorem directPushTwo_reaches_cursor (r : Nat → Word) (m : Memory) (data : Word)
    (s : State) (width : AtWidthBranch r m data 0 3 2 s)
    (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 2) 184 entry image.size)
    (object : DisjointRead (r 2) 184 (r 10 + 16) 8)
    (cursorCode : DisjointRead (r 10 + 28) 4 entry image.size)
    (capacity : readLE m (r 10 + 16) 8 = 3)
    (byte0 : readLE m data 1 = 0x02) (byte1 : readLE m (data + 1) 1 = 0xaa)
    (byte2 : readLE m (data + 2) 1 = 0xbb) :
    Arrives s (fun t =>
      t.pc = entry + 244 ∧ t.mem = directPayloadMemory r m ∧
      t.regs = put
        (put (put (put (put (put s.regs 13 3) 11 1) 14 0) 9 data) 7 3) 6 3 ∧
      readLE m data 1 = 0x02 ∧ readLE m (data + 1) 1 = 0xaa ∧
      readLE m (data + 2) 1 = 0xbb) := by
  obtain ⟨mid, firstRun, pc, mem, regs, first, second, third⟩ :=
    directPushTwo_reaches_payload r m data s width mapped code object capacity byte0 byte1 byte2
  obtain ⟨_, _, h5, h6, h7, h8, h9, h12, h13, keep⟩ := width
  have h10 : s.regs 10 = r 10 := keep 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have mid6 : mid.regs 6 = 0 := by simp [regs, put_apply, h6]
  have mid10 : mid.regs 10 = r 10 := by simp [regs, put_apply, h10]
  have opWidth : OpcodeTable.width 2 = 3 := by decide
  rw [opWidth] at h12
  have mid12 : mid.regs 12 = 3 := by simp [regs, put_apply, h12]
  have prefixMapped :=
    (mapped.afterStore 8 (r 10) (code.storeField 176 8 (by decide))).afterStore 8
      (OpcodeTable.record 2) (code.storeField 72 8 (by decide))
  obtain ⟨out, suffix, outPC, outMem, outRegs⟩ :=
    payloadBound_stores_cursor r m mid pc mem mid6 mid10 mid12 prefixMapped cursorCode
  refine ⟨out, firstRun.trans suffix, outPC, outMem, ?_, first, second, third⟩
  rw [outRegs, regs]

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
