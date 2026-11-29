import BtcVerified.Impl.Btcd.RiscV.SuccessMapKeysImage
import BtcVerified.Impl.Btcd.RiscV.Text
import BtcVerified.Script.OpSuccess

/-!
  # Linked key literal for btcd's success-opcode map

  The pinned Go initializer passes each of the 87 bytes in this literal to
  runtime.mapassign, in array order. This module relates the input bytes of
  that loop to BIP342. Live map allocation and insertion are separate from
  the contents of the read-only literal.

  Checked claims:
  * For each of the 256 opcode bytes, presence in the linked literal is
    equivalent to membership in the independent BIP342 success set.
  * Any memory that maps the literal has precisely the BIP342 success set
    at the key addresses used by the initializer.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapKeys

/-- The linked key literal contains exactly the BIP342 OP_SUCCESSx bytes. -/
theorem contains_eq (op : UInt8) : bytes.contains op.toBitVec = Script.isOpSuccess op := by
  have checked : ∀ h l : Fin 16, let byte := UInt8.ofNat (16 * h.val + l.val)
    bytes.contains byte.toBitVec = Script.isOpSuccess byte := by decide +kernel
  have bound := op.toNat_lt
  let h : Fin 16 := ⟨op.toNat / 16, by omega⟩
  let l : Fin 16 := ⟨op.toNat % 16, by omega⟩
  have combine : 16 * h.val + l.val = op.toNat := Nat.div_add_mod _ _
  simpa only [combine, UInt8.ofNat_toNat] using checked h l

/-- With the literal mapped, an opcode is OP_SUCCESSx exactly when one
of the initializer's key addresses holds its byte. -/
theorem exists_mapped_key_iff (m : Memory) (mapped : Text.Mapped entry bytes m) (op : UInt8) :
    (∃ (i : Nat) (_ : i < bytes.size), m (entry + BitVec.ofNat 64 i) = op.toBitVec) ↔
      Script.isOpSuccess op = true := by
  rw [← contains_eq, Array.contains_iff_mem, Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, key⟩
    rw [mapped i hi, getElem!_pos bytes i hi] at key
    exact ⟨i, hi, key⟩
  · rintro ⟨i, hi, key⟩
    exact ⟨i, hi, (mapped i hi).trans ((getElem!_pos bytes i hi).trans key)⟩

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapKeys
