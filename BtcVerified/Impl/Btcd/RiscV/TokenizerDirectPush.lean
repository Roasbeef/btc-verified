import BtcVerified.Impl.Btcd.RiscV.TokenizerLookup

/-!
  # Entering the linked tokenizer's direct-push path

  A direct push saves the tokenizer and opcode record, reads the slice capacity,
  and adjusts the script pointer and remaining length. This leaf stops at the
  successful payload-bound fallthrough, before any tokenizer cursor mutation.

  Checked claims:
  * For the concrete script `02 aa bb`, the linked width branch reaches the
    payload-bound fallthrough with both frame stores and exact registers.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 8192

/-- The two frame words saved before a multi-byte token adjusts its slice. -/
def directPushPrefixMemory (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 m (r 2 + 176) (r 10)) (r 2 + 72) (OpcodeTable.record 2)

/-- The direct push of two bytes reaches the successful payload-bound fallthrough. -/
theorem directPushTwo_reaches_payload (r : Nat → Word) (m : Memory) (data : Word)
    (s : State) (width : AtWidthBranch r m data 0 3 2 s)
    (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 2) 184 entry image.size)
    (object : DisjointRead (r 2) 184 (r 10 + 16) 8)
    (capacity : readLE m (r 10 + 16) 8 = 3)
    (byte0 : readLE m data 1 = 0x02) (byte1 : readLE m (data + 1) 1 = 0xaa)
    (byte2 : readLE m (data + 2) 1 = 0xbb) :
    Arrives s (fun t =>
      t.pc = entry + 238 ∧ t.mem = directPushPrefixMemory r m ∧
      t.regs = put (put (put (put (put s.regs 13 3) 11 1) 14 0) 9 data) 7 3 ∧
      readLE m data 1 = 0x02 ∧ readLE m (data + 1) 1 = 0xaa ∧
      readLE m (data + 2) 1 = 0xbb) := by
  rcases s with ⟨pcNow, regs, mem⟩
  obtain ⟨pc, same, h5, h6, h7, h8, h9, h12, h13, keep⟩ := width
  have opWidth : OpcodeTable.width 2 = 3 := by decide
  rw [opWidth] at pc h12 h13
  change pcNow = _ at pc
  rw [ite_eq_right (by decide)] at pc
  subst pcNow
  change mem = m at same
  subst mem
  simp only at h5 h6 h7 h8 h9 h12 h13 keep
  have h2 : regs 2 = r 2 := keep 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h10 : regs 10 = r 10 := keep 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have firstMapped := mapped.afterStore 8 (r 10) (code.storeField 176 8 (by decide))
  have secondMapped := firstMapped.afterStore 8 (OpcodeTable.record 2)
    (code.storeField 72 8 (by decide))
  token_step 206 2 (.sd 2 10 176)
  rw [h2, h10]
  token_step 208 2 (.sd 2 5 72)
  rw [h2, h5]
  token_step 210 2 (.load 13 10 8 16)
  rw [h10]
  have capRead : readLE (directPushPrefixMemory r m) (r 10 + 16) 8 = 3 := by
    dsimp only [directPushPrefixMemory, store64]
    exact ((object.storeField 72 8 (by decide)).read_store _ _).trans
      (((object.storeField 176 8 (by decide)).read_store _ _).trans capacity)
  rw [show store64 (store64 m (r 2 + 176) (r 10)) (r 2 + 72)
    (OpcodeTable.record 2) = directPushPrefixMemory r m from rfl, capRead]
  token_step 212 2 (.addi 11 0 1)
  token_step 214 4 (.bge 11 12 334)
  rw [h12]
  simp only [decide_eq_true_eq, BitVec.toInt_ofNat]
  rw [ite_eq_right (by decide)]
  token_step 218 4 (.sub 14 8 13)
  rw [h8]
  token_step 222 2 (.srai 14 14 63)
  token_step 224 2 (.band 14 14 8)
  rw [h8]
  token_step 226 2 (.sub 13 13 8)
  rw [h8]
  token_step 228 2 (.add 9 9 14)
  rw [h9]
  token_step 230 4 (.sub 7 7 8)
  rw [h7, h8]
  token_step 234 4 (.blt 7 12 118)
  rw [h12]
  simp only [decide_eq_true_eq, BitVec.toInt_ofNat]
  rw [ite_eq_right (by decide)]
  refine ⟨_, .refl, rfl, rfl, ?_, byte0, byte1, byte2⟩
  funext i
  by_cases i7 : i = 7 <;> by_cases i9 : i = 9 <;> by_cases i11 : i = 11 <;>
    by_cases i13 : i = 13 <;> by_cases i14 : i = 14 <;>
    simp [put_apply, i7, i9, i11, i13, i14]

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
