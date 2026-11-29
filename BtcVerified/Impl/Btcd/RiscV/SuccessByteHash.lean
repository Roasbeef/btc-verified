import BtcVerified.Impl.Btcd.RiscV.Execution
import BtcVerified.Impl.Btcd.RiscV.SuccessHashFallbackImage
import BtcVerified.Impl.Btcd.RiscV.SuccessMapTargets

/-!
  # Linked Go map hash for a one-byte key

  Go 1.26.11's runtime/hash64.go defines mix as the XOR of the two halves
  of an unsigned 128-bit product. At key length one, the three indexed byte
  reads all select the same byte, and the second input word is zero.

  Checked claims:
  * The linked runtime.memhashFallback returns the one-byte Go hash for the
    input byte, seed and live keys, without modifying memory.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ByteHash

/-- Go's mix of two words is the XOR of the halves of their unsigned product. -/
def mix (a b : Word) : Word :=
  let product := a.zeroExtend 128 * b.zeroExtend 128
  (product >>> 64).truncate 64 ^^^ product.truncate 64

private def mixConstant : Word := 0x1d8e4e27c47d124f

/-- The fallback hash mixes the byte repeated in the low three lanes, a
length of one, and the seed and two runtime key words from hash64.go. -/
def hash (byte : BitVec 8) (seed key0 key1 : Word) : Word :=
  let b := byte.zeroExtend 64
  mix (mixConstant ^^^ 1) (mix ((b ||| (b <<< 8) ||| (b <<< 16)) ^^^ key1) (seed ^^^ key0))

private def high (a b : Word) : Word :=
  ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64

private theorem mix_eq (a b : Word) :
    mix a b = high a b ^^^ (a * b) := by
  have low : (a.zeroExtend 128 * b.zeroExtend 128).truncate 64 = a * b := by
    change ((a.setWidth 128 * b.setWidth 128).setWidth 64) = a * b
    rw [BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128)]
    simp [BitVec.setWidth_setWidth_of_le]
  simp only [mix, high, low]

private theorem mixComm (a b : Word) : mix a b = mix b a := by
  unfold mix
  rw [BitVec.mul_comm (a.zeroExtend 128) (b.zeroExtend 128)]

private theorem linkedArithmetic (byte : BitVec 8) (seed key0 key1 : Word) :
    let b := byte.zeroExtend 64
    let a := key0 ^^^ seed ^^^ 0
    let c := ((b <<< 16) ||| ((b <<< 8) ||| b)) ^^^ key1
    let inner := high a c ^^^ (a * c)
    let factor := hashConstant ^^^ 1
    (inner * factor) ^^^ high inner factor = hash byte seed key0 key1 := by
  dsimp only
  rw [show hashConstant = mixConstant by decide, BitVec.xor_comm (_ * _), ← mix_eq, ← mix_eq,
    mixComm _ (mixConstant ^^^ 1)]
  unfold hash
  congr 1
  rw [mixComm]
  congr 1
  · congr 1
    let b : Word := byte.zeroExtend 64
    rw [BitVec.or_comm (b <<< (16 : Nat)), BitVec.or_comm (b <<< (8 : Nat)) b]
  · rw [show (key0 ^^^ seed) ^^^ (0 : Word) = key0 ^^^ seed from BitVec.xor_zero,
      BitVec.xor_comm key0 seed]

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

set_option maxRecDepth 8192 in
/-- At length one the linked fallback returns the Go byte hash in x10,
preserves the input stack pointer, link, goroutine register and memory,
and returns to the aligned address in x1. -/
theorem returns_byte_hash (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped entry image m) (length : r 12 = 1)
    (constant : readLE m hashConstantAddr 8 = hashConstant)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨entry, r, m⟩ (fun s =>
      s.pc = r 1 ∧ s.regs 1 = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧
      s.regs 10 = hash (m (r 10)) (r 11) (readLE m hashKey 8) (readLE m (hashKey + 8) 8) ∧
      s.mem = m) := by
  symbol_step (entry, image, mapped) 0 4 (.auipc 5 0xaf7000)
  symbol_step (entry, image, mapped) 4 4 (.load 5 5 8 0x310)
  rw [show entry + 0#64 + 0xaf7000 + 0x310 = hashKey by decide]
  symbol_step (entry, image, mapped) 8 4 (.bxor 5 5 11)
  symbol_step (entry, image, mapped) 12 4 (.beq 12 0 460)
  rw [length, ite_eq_right (by decide : ¬ (((1 : Word) == 0) = true))]
  symbol_step (entry, image, mapped) 16 2 (.addi 6 0 4)
  symbol_step (entry, image, mapped) 18 4 (.bltu 12 6 412)
  rw [length, zeroAdd,
    ite_eq_left (by decide : decide ((1 : Word).toNat < (4 : Word).toNat) = true)]
  symbol_step (entry, image, mapped) 430 4 (.load 6 10 1 0)
  symbol_step (entry, image, mapped) 434 4 (.srli 8 12 1)
  rw [length, show (1 : Word) >>> 1 = 0 by decide]
  symbol_step (entry, image, mapped) 438 2 (.add 8 8 10)
  rw [zeroAdd]
  symbol_step (entry, image, mapped) 440 4 (.load 8 8 1 0)
  symbol_step (entry, image, mapped) 444 2 (.slli 8 8 8)
  symbol_step (entry, image, mapped) 446 4 (.bor 6 8 6)
  symbol_step (entry, image, mapped) 450 4 (.addi 8 12 (-1))
  rw [length, show (1 : Word) + (-1) = 0 by decide]
  symbol_step (entry, image, mapped) 454 2 (.add 8 8 10)
  rw [zeroAdd]
  symbol_step (entry, image, mapped) 456 4 (.load 8 8 1 0)
  symbol_step (entry, image, mapped) 460 2 (.slli 8 8 16)
  symbol_step (entry, image, mapped) 462 4 (.bor 7 8 6)
  symbol_step (entry, image, mapped) 466 2 (.addi 6 0 0)
  symbol_step (entry, image, mapped) 468 4 (.jal 0 10)
  symbol_step (entry, image, mapped) 478 4 (.auipc 8 0x63f000)
  symbol_step (entry, image, mapped) 482 4 (.load 8 8 8 0x65a)
  rw [show entry + 478#64 + 0x63f000 + 0x65a = hashConstantAddr by decide, constant]
  symbol_step (entry, image, mapped) 486 2 (.bxor 8 8 12)
  rw [length]
  symbol_step (entry, image, mapped) 488 4 (.auipc 9 0xaf7000)
  symbol_step (entry, image, mapped) 492 4 (.load 9 9 8 0x130)
  rw [show entry + 488#64 + 0xaf7000 + 0x130 = hashKey + 8 by decide]
  symbol_step (entry, image, mapped) 496 4 (.bxor 7 7 9)
  symbol_step (entry, image, mapped) 500 4 (.bxor 5 5 6)
  symbol_step (entry, image, mapped) 504 4 (.mulhu 6 5 7)
  symbol_step (entry, image, mapped) 508 4 (.mul 9 5 7)
  symbol_step (entry, image, mapped) 512 4 (.bxor 5 6 9)
  symbol_step (entry, image, mapped) 516 4 (.mulhu 6 5 8)
  symbol_step (entry, image, mapped) 520 4 (.mul 7 5 8)
  symbol_step (entry, image, mapped) 524 4 (.bxor 10 7 6)
  apply retireReturn (Text.decodedStep (entry := entry) (image := image) (by decide)
    528 4 (.jalr 0 1 0) (by decide) (by decide) (by decide) (by decide) _ _ mapped)
    ((Text.readText (by decide) mapped 528 4 (by decide)).trans (by decide))
  refine ⟨?_, rfl, rfl, rfl, ?_, rfl⟩
  · simpa [execute, reg, put_apply] using aligned
  · let b := readLE m (r 10) 1
    let key0 := readLE m hashKey 8
    let key1 := readLE m (hashKey + 8) 8
    let a := key0 ^^^ r 11 ^^^ (0 : Word)
    let c := ((b <<< 16) ||| ((b <<< 8) ||| b)) ^^^ key1
    let inner := high a c ^^^ (a * c)
    let factor := hashConstant ^^^ 1
    change (inner * factor) ^^^ high inner factor = hash (m (r 10)) (r 11) key0 key1
    simp only [inner, a, c, b, factor, readByte]
    exact linkedArithmetic (m (r 10)) (r 11) key0 key1

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.ByteHash
