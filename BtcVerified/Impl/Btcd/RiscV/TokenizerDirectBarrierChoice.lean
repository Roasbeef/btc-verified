import BtcVerified.Impl.Btcd.RiscV.TokenizerDirectPayload

/-!
  # Choosing the linked direct-push write-barrier path

  After storing the direct-push cursor, the linked tokenizer reads Go's
  write-barrier flag. A zero flag branches to the disabled continuation. A
  nonzero flag loads the old opcode pointer and calls the runtime trampoline.

  Checked claims:
  * For `02 aa bb`, the disabled path reaches `Next+272` without changing memory.
  * For `02 aa bb`, the enabled path reaches the actual runtime trampoline with
    return PC `Next+264`, the old opcode pointer, and unchanged memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 8192

/-- The PC-relative four-byte flag read by the direct-push continuation. -/
def directBarrierFlag : Word := 0xb1c310

/-- The runtime write-barrier trampoline called by the direct-push continuation. -/
def directBarrierTarget : Word := 0x282080

private theorem cursorState_selects_barrier (r : Nat → Word) (m : Memory)
    (s : State) (pc : s.pc = entry + 244) (mem : s.mem = directPayloadMemory r m)
    (h10 : s.regs 10 = r 10) (mapped : Text.Mapped entry image (directPayloadMemory r m)) :
    Arrives s (fun t => t.mem = directPayloadMemory r m ∧
      if readLE (directPayloadMemory r m) directBarrierFlag 4 = 0 then
        (t.pc = entry + 272 ∧ t.regs 6 = 0 ∧
        ∀ i, i ≠ 6 → t.regs i = s.regs i)
      else
        (t.pc = directBarrierTarget ∧ t.regs 1 = entry + 264 ∧
        t.regs 6 = readLE (directPayloadMemory r m) (r 10 + 40) 8 ∧
        ∀ i, i ≠ 1 → i ≠ 6 → t.regs i = s.regs i)) := by
  rcases s with ⟨pcNow, regs, memory⟩
  change pcNow = _ at pc
  subst pcNow
  change memory = _ at mem
  subst memory
  simp only at h10
  have flagAddress : entry + BitVec.ofNat 64 244 + 0x846000 + 0x57c = directBarrierFlag := by
    decide
  token_step 244 4 (.auipc 6 0x846000)
  token_step 248 4 (.load 6 6 4 0x57c)
  rw [flagAddress]
  token_step 252 4 (.beq 6 0 20)
  by_cases disabled : readLE (directPayloadMemory r m) directBarrierFlag 4 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr disabled)]
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_left disabled]
    refine ⟨rfl, ?_, ?_⟩
    · simp [put_apply, disabled]
    · intro i h6
      simp [put_apply, h6]
  · rw [ite_eq_right (fun h => disabled (beq_iff_eq.mp h))]
    token_step 256 4 (.load 6 10 8 40)
    rw [h10]
    token_step 260 4 (.jal 1 (-0x53d24))
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_right disabled]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change entry + BitVec.ofNat 64 260 + (4 : Word) = entry + 264
      decide
    · simp [put_apply]
    · intro i h1 h6
      simp [put_apply, h1, h6]

/-- The concrete `02 aa bb` direct push reaches the linked barrier choice after
publishing cursor three, with exact disabled and enabled successor states. -/
theorem directPushTwo_reaches_barrier_choice (r : Nat → Word) (m : Memory) (data : Word)
    (s : State) (width : AtWidthBranch r m data 0 3 2 s)
    (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 2) 184 entry image.size)
    (object : DisjointRead (r 2) 184 (r 10 + 16) 8)
    (cursorCode : DisjointRead (r 10 + 28) 4 entry image.size)
    (capacity : readLE m (r 10 + 16) 8 = 3)
    (byte0 : readLE m data 1 = 0x02) (byte1 : readLE m (data + 1) 1 = 0xaa)
    (byte2 : readLE m (data + 2) 1 = 0xbb) :
    let cursorRegs := put
      (put (put (put (put (put s.regs 13 3) 11 1) 14 0) 9 data) 7 3) 6 3
    Arrives s (fun t => t.mem = directPayloadMemory r m ∧
      if readLE (directPayloadMemory r m) directBarrierFlag 4 = 0 then
        (t.pc = entry + 272 ∧ t.regs 6 = 0 ∧
        ∀ i, i ≠ 6 → t.regs i = cursorRegs i)
      else
        (t.pc = directBarrierTarget ∧ t.regs 1 = entry + 264 ∧
        t.regs 6 = readLE (directPayloadMemory r m) (r 10 + 40) 8 ∧
        ∀ i, i ≠ 1 → i ≠ 6 → t.regs i = cursorRegs i)) := by
  dsimp only
  obtain ⟨mid, firstRun, pc, mem, regs, _, _, _⟩ :=
    directPushTwo_reaches_cursor r m data s width mapped code object cursorCode capacity
      byte0 byte1 byte2
  obtain ⟨_, _, _, _, _, _, _, _, _, keep⟩ := width
  have start10 : s.regs 10 = r 10 := keep 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have mid10 : mid.regs 10 = r 10 := by simp [regs, put_apply, start10]
  have prefixMapped :=
    (mapped.afterStore 8 (r 10) (code.storeField 176 8 (by decide))).afterStore 8
      (OpcodeTable.record 2) (code.storeField 72 8 (by decide))
  have cursorMapped := prefixMapped.afterStore 4 3 cursorCode
  obtain ⟨out, secondRun, outMem, choice⟩ :=
    cursorState_selects_barrier r m mid pc mem mid10 cursorMapped
  refine ⟨out, firstRun.trans secondRun, outMem, ?_⟩
  rw [regs] at choice
  exact choice

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
