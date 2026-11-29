import BtcVerified.Impl.Btcd.RiscV.TokenizerDirectBarrierChoice
import Std.Tactic.BVDecide

/-!
  # Publishing the direct-push record and payload length

  The linked tokenizer continues from the write-barrier-disabled branch of a
  direct push. It saves the opcode record, verifies the record width against
  the available bytes, and writes the payload length and capacity. Separate
  suffixes follow the disabled barrier to the payload pointer store and RET.

  Checked claims:
  * For the concrete `02 aa bb` direct push, the linked instructions reach
    `Next+304` with record two and two-byte payload length and capacity.
  * With the barrier disabled, the suffix stores the payload pointer and
    returns true after restoring the caller's stack and return address.
-/

namespace BtcVerified.Impl.Btcd.RiscV.Tokenizer

set_option maxRecDepth 65536

/-- The direct-push record, payload length, and capacity written by the linked
disabled-barrier continuation. -/
def directPublishPrefixMemory (r : Nat → Word) (m : Memory) : Memory :=
  let opcode := store64 m (r 10 + 40) (r 5)
  let length := store64 opcode (r 10 + 56) 2
  store64 length (r 10 + 64) 2

/-- From the disabled direct-push barrier branch, the linked tokenizer checks
the width-three record and publishes the opcode record and two-byte payload
length and capacity before computing the payload pointer. -/
theorem directPushTwo_publishes_length (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (code : DisjointRead (r 10 + 40) 32 entry image.size)
    (recordSafe : DisjointRead (r 10 + 40) 8 (OpcodeTable.record 2 + 24) 8)
    (record : r 5 = OpcodeTable.record 2)
    (width : readLE m (OpcodeTable.record 2 + 24) 8 = 3)
    (remaining : r 13 = 3) :
    Arrives ⟨entry + 272, r, m⟩ (fun s =>
      s.pc = entry + 304 ∧ s.mem = directPublishPrefixMemory r m ∧
      s.regs = put (put r 5 2) 6 1) := by
  let first := store64 m (r 10 + 40) (r 5)
  let second := store64 first (r 10 + 56) 2
  have firstMapped := mapped.afterStore 8 (r 5) (code.storeField 0 8 (by decide))
  have secondMapped := firstMapped.afterStore 8 2 (code.storeField 16 8 (by decide))
  have off16 : r 10 + 40 + BitVec.ofNat 64 16 = r 10 + 56 := by bv_decide
  simp only [BitVec.add_zero] at firstMapped secondMapped
  rw [off16] at secondMapped
  have recordRead : readLE first (r 5 + 24) 8 = 3 := by
    rw [record]
    exact (recordSafe.read_store m (r 5)).trans width
  token_step 272 4 (.sd 10 5 40)
  token_step 276 4 (.load 5 5 8 24)
  rw [recordRead]
  token_step 280 4 (.bltu 13 5 1118)
  rw [remaining]
  simp only [decide_eq_true_eq]
  rw [ite_eq_right (by decide)]
  token_step 284 2 (.addi 6 0 1)
  token_step 286 4 (.bltu 5 6 1108)
  token_step 290 2 (.addi 5 5 (-1))
  token_step 292 4 (.sd 10 5 56)
  token_step 296 4 (.addi 5 13 (-1))
  rw [remaining]
  token_step 300 4 (.sd 10 5 64)
  rw [show (3 : Word) + (-1) = 2 by decide]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  funext i
  by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;>
    simp [put_apply, h5, h6]

/-- Memory after the disabled-barrier path stores its direct-push payload pointer. -/
def directPublishPointerMemory (r : Nat → Word) (m : Memory) : Memory :=
  store64 m (r 10 + 48) (r 9 + 1)

/-- With the linked write-barrier flag disabled, the direct-push continuation
stores the payload pointer one byte after the opcode and reaches its epilogue. -/
theorem directPushTwo_publishes_pointer (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (disabled : readLE m directBarrierFlag 4 = 0) :
    Arrives ⟨entry + 304, r, m⟩ (fun s =>
      s.pc = entry + 340 ∧ s.mem = directPublishPointerMemory r m ∧
      s.regs = put (put r 5 0) 6 (r 9 + 1)) := by
  have flagAddress : entry + BitVec.ofNat 64 304 + 0x846000 + 0x540 =
      directBarrierFlag := by decide
  token_step 304 4 (.auipc 5 0x846000)
  token_step 308 4 (.load 5 5 4 0x540)
  rw [flagAddress, disabled]
  token_step 312 4 (.addi 6 9 1)
  token_step 316 4 (.beq 5 0 20)
  token_step 336 4 (.sd 10 6 48)
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  funext i
  by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;>
    simp [put_apply, h5, h6]

/-- The direct-push success epilogue loads the saved return address, restores
the caller's stack, and returns true with no further memory change. -/
theorem directPushTwo_success_return (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m)
    (ra : Word) (saved : readLE m (r 2) 8 = ra)
    (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨entry + 340, r, m⟩ (fun s =>
      s.pc = ra ∧ s.mem = m ∧
      s.regs = put (put (put r 10 1) 1 ra) 2 (r 2 + 168)) := by
  token_step 340 2 (.addi 10 0 1)
  token_step 342 2 (.load 1 2 8 0)
  rw [saved]
  token_step 344 4 (.addi 2 2 168)
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    348 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ mapped)
    ((Text.readText (by decide) mapped 348 4 (by decide)).trans (by decide))
  exact ⟨by simpa [execute, reg, put] using aligned, rfl, rfl⟩

end BtcVerified.Impl.Btcd.RiscV.Tokenizer
