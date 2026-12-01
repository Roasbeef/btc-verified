import Txscript.Crypto.Secp.Arith
import Txscript.Crypto.Secp.Limbs

/-!
  # Field operations proved from `field.go`

  The first of the field contracts of `Arith.lean` proved from the
  translated body rather than assumed. The method reads limbs through the
  array access of the struct field `n` (`array_acc`) and the result is
  related to `fvNat` by the limb lemmas of `Limbs.lean`.

  Checked claims:
  * `and_one_eq_one_iff`: a word ANDed with 1 is 1 exactly when it is odd.
  * `wpFieldIsOdd`: `FieldVal.IsOdd` meets `FieldIsOddContract`, from the
    type assumptions of `FieldVal` (its method bodies).
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

/-- A 32-bit word ANDed with 1 is 1 exactly when it is odd. -/
theorem and_one_eq_one_iff (a : w32) : (a &&& 1 = 1) ↔ a.toNat % 2 = 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and, Nat.and_one_is_mod] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, Nat.and_one_is_mod, h]

omit [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- `FieldVal.IsOdd` meets its contract: it tests the low bit of the low limb,
which is the parity of the value. -/
theorem wpFieldIsOdd : FieldIsOddContract GF := by
  intro f v dq hv
  wp_start as Hf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hf
  iStructNamed Hf
  obtain ⟨⟨l⟩⟩ := v
  obtain ⟨hl, -, -⟩ := hv.1
  simp only at hl
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ =>
    icases array_acc (V := w32) _ (sint.Z (W64 0)) dq 10
      (array.mk 10 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]) a0 (by decide) rfl $$ n
      with ⟨H0, Hn⟩
    wp_auto
    ihave n := Hn $$ %a0 [H0]
    · iexact H0
    have h1 : (W32 1 : w32) = 1 := by decide
    have hpar : decide (a0 &&& W32 1 = W32 1) =
        decide (fvNat ⟨⟨[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]⟩⟩ % 2 = 1) := by
      rw [h1]
      simp only [fvNat, limbsNat_mod_two (w := 26) (by decide)]
      exact decide_eq_decide.mpr (and_one_eq_one_iff a0)
    rw [hpar]
    iapply HΦ
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end
end TxscriptSecp
end Perennial
