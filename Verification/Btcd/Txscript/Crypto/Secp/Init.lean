import Txscript.Crypto.Secp.Arith

/-!
  # The generator and the group order as Go values, from their bodies

  The dcrd fork builds the two constants the verify path needs from byte
  literals: `makeJacobianG` packs the big-endian bytes of `Gx` and `Gy` with
  `FieldVal.SetBytes` and sets `Z = 1` with `SetInt`, and
  `ecdsa.makeOrderAsFieldVal` packs the bytes of `n`. Both are proved here
  from their translated bodies and the `SetBytes` and `SetInt` contracts of
  `SecpArith`: the literals are read by kernel evaluation and compared with
  BtcLean's `Point.generator` and `groupOrder`.

  Checked claims:
  * `gxBytes_natOfBytes`, `gyBytes_natOfBytes`, `orderBytes_natOfBytes`: the
    three literals read as `Gx`, `Gy` and `n`, each below `p`.
  * `wpMakeJacobianG`: `makeJacobianG()` returns a point with normalized
    coordinates, `Z = 1`, representing the generator.
  * `wpMakeOrderAsFieldVal`: `makeOrderAsFieldVal()` returns `n` as a
    normalized field value.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

/-- The affine `x` of the generator. -/
def generatorX : Nat := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The affine `y` of the generator. -/
def generatorY : Nat := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- The generator is the affine point `(generatorX, generatorY)`. -/
theorem generator_eq : Point.generator = .affine generatorX generatorY := rfl

/-- The bytes of the Go literal `gx` in `makeJacobianG`. -/
abbrev gxBytes : List w8 :=
  [W8 121, W8 190, W8 102, W8 126, W8 249, W8 220, W8 187, W8 172, W8 85, W8 160, W8 98,
    W8 149, W8 206, W8 135, W8 11, W8 7, W8 2, W8 155, W8 252, W8 219, W8 45, W8 206, W8 40,
    W8 217, W8 89, W8 242, W8 129, W8 91, W8 22, W8 248, W8 23, W8 152]

/-- The bytes of the Go literal `gy` in `makeJacobianG`. -/
abbrev gyBytes : List w8 :=
  [W8 72, W8 58, W8 218, W8 119, W8 38, W8 163, W8 196, W8 101, W8 93, W8 164, W8 251,
    W8 252, W8 14, W8 17, W8 8, W8 168, W8 253, W8 23, W8 180, W8 72, W8 166, W8 133, W8 84,
    W8 25, W8 156, W8 71, W8 208, W8 143, W8 251, W8 16, W8 212, W8 184]

/-- The bytes of the Go literal `order` in `makeOrderAsFieldVal`. -/
abbrev orderBytes : List w8 :=
  [W8 255, W8 255, W8 255, W8 255, W8 255, W8 255, W8 255, W8 255, W8 255, W8 255, W8 255,
    W8 255, W8 255, W8 255, W8 255, W8 254, W8 186, W8 174, W8 220, W8 230, W8 175, W8 72,
    W8 160, W8 59, W8 191, W8 210, W8 94, W8 140, W8 208, W8 54, W8 65, W8 65]

/-- The literal `gx` reads as the generator's `x`, which is below `p`. -/
theorem gxBytes_natOfBytes :
    natOfBytes (toU8 gxBytes) = generatorX ∧ generatorX < fieldPrime := by
  decide +kernel

/-- The literal `gy` reads as the generator's `y`, which is below `p`. -/
theorem gyBytes_natOfBytes :
    natOfBytes (toU8 gyBytes) = generatorY ∧ generatorY < fieldPrime := by
  decide +kernel

/-- The literal `order` reads as the group order `n`, which is below `p`. -/
theorem orderBytes_natOfBytes :
    natOfBytes (toU8 orderBytes) = groupOrder ∧ groupOrder < fieldPrime := by
  decide +kernel

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

/-- With the field contracts, `makeJacobianG()` returns a Jacobian point whose
coordinates are normalized, whose `Z` is `1`, and which represents the
generator `G`. -/
theorem wpMakeJacobianG (A : SecpArith GF)
    [FuncUnfold secp256k1.v4.makeJacobianG [] secp256k1.v4.makeJacobianG.impl] :
    {{ (True : IProp GF) }}
      (App (Val #(functions secp256k1.v4.makeJacobianG [])) (Val #()))
    {{ (J : secp256k1.v4.JacobianPoint), RET #J;
        ⌜JacRep J Point.generator ∧ fvNat J.Z' = 1⌝ }} := by
  wp_start
  wp_auto
  ihave %Hgn := typedPointsto_not_null _ _ _ $$ G
  iStructNamed G
  try wp_auto
  obtain ⟨hgx, hgxp⟩ := gxBytes_natOfBytes
  obtain ⟨hgy, hgyp⟩ := gyBytes_natOfBytes
  wp_apply (A.fieldSetBytes _ gx_ptr _ (array.mk 32 gxBytes) (DFrac.own 1) rfl) $$ [$X $gx]
    as %x ⟨X, gx, %Hx⟩
  try wp_auto
  wp_apply (A.fieldSetBytes _ gy_ptr _ (array.mk 32 gyBytes) (DFrac.own 1) rfl) $$ [$Y $gy]
    as %y ⟨Y, gy, %Hy⟩
  try wp_auto
  wp_apply (A.fieldSetInt _ _ (W16 1)) $$ [$Z] as %z ⟨Z, %Hz⟩
  try wp_auto
  ihave G : G_ptr ↦ secp256k1.v4.JacobianPoint.mk x y z $$ [X Y Z]
  · iapply typedPointsto_combine _ _ _ Hgn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  iapply HΦ
  ipureintro
  obtain ⟨hxn, hxv⟩ := Hx (by rw [hgx]; exact hgxp)
  obtain ⟨hyn, hyv⟩ := Hy (by rw [hgy]; exact hgyp)
  have hz1 : fvNat z = 1 := by rw [Hz.2]; rfl
  refine ⟨⟨hxn, hyn, Hz.1, ?_, ?_, ?_⟩, hz1⟩
  · simp only [hz1, Nat.cast_one, isUnit_one]
  · simp only [hz1, hxv, hgx, Nat.cast_one, one_pow, mul_one]; rfl
  · simp only [hz1, hyv, hgy, Nat.cast_one, one_pow, mul_one]; rfl

/-- With the field contracts, `ecdsa.makeOrderAsFieldVal()` returns the group
order `n` as a normalized field value. -/
theorem wpMakeOrderAsFieldVal (A : SecpArith GF)
    [FuncUnfold secp256k1.v4.ecdsa.makeOrderAsFieldVal []
      secp256k1.v4.ecdsa.makeOrderAsFieldVal.impl] :
    {{ (True : IProp GF) }}
      (App (Val #(functions secp256k1.v4.ecdsa.makeOrderAsFieldVal [])) (Val #()))
    {{ (v : secp256k1.v4.FieldVal), RET #v; ⌜FvNorm v ∧ fvNat v = groupOrder⌝ }} := by
  wp_start
  wp_auto
  obtain ⟨hn, hnp⟩ := orderBytes_natOfBytes
  wp_apply (A.fieldSetBytes f_ptr order_ptr _ (array.mk 32 orderBytes) (DFrac.own 1) rfl)
    $$ [$f $order] as %v ⟨f, order, %Hv⟩
  try wp_auto
  iapply HΦ
  ipureintro
  rw [← hn]
  exact Hv (by rw [hn]; exact hnp)

end
end TxscriptSecp
end Perennial
