import Txscript.Crypto.Contracts
import Txscript.Crypto.Secp.EcdsaVerify
import Txscript.Crypto.Secp.SchnorrArith
import Txscript.Crypto.Secp.FieldBasic
import Mathlib.FieldTheory.Finite.Basic

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open _root_.BtcLean.Btcd.Secp
open github_com.decred.dcrd.dcrec
open TxscriptCrypto _root_.BtcLean.Btcd.ScriptCrypto

/-- `isOnCurve` arithmetic: `y² ≡ x³ + 7` read off the contracts. -/
theorem onCurve_check {x y a1 y2 a2 a3 a4 r : Nat}
    (h : y * y % fieldPrime = (x * x * x + curveB) % fieldPrime)
    (ha1 : a1 % fieldPrime = y * y % fieldPrime) (hy2 : y2 = a1 % fieldPrime)
    (ha2 : a2 % fieldPrime = x * x % fieldPrime) (ha3 : a3 % fieldPrime = a2 * x % fieldPrime)
    (ha4 : a4 = a3 + 7) (hr : r = a4 % fieldPrime) : y2 = r := by
  subst hy2 hr ha4
  rw [← ZMod.natCast_eq_natCast_iff'] at h ha1 ha2 ha3 ⊢
  push_cast at h ha1 ha2 ha3 ⊢
  rw [ha1, h, ha3, ha2]
  simp [curveB]

/-- `ToAffine` arithmetic: with `zi ≡ Z^(p-2)` for a unit `Z`, `X·zi²` and
`Y·zi³` are `x` and `y`. -/
theorem toAffine_check (F : SchnorrFacts) {x y X Y Z zi t t' a b : Nat}
    (hu : IsUnit (Z : ZMod fieldPrime))
    (hX : (X : ZMod fieldPrime) = x * (Z : ZMod fieldPrime) ^ 2)
    (hY : (Y : ZMod fieldPrime) = y * (Z : ZMod fieldPrime) ^ 3)
    (hzi : zi % fieldPrime = Z ^ (fieldPrime - 2) % fieldPrime)
    (ht : t % fieldPrime = zi * zi % fieldPrime)
    (ha : a % fieldPrime = X * t % fieldPrime)
    (ht' : t' % fieldPrime = t * zi % fieldPrime)
    (hb : b % fieldPrime = Y * t' % fieldPrime) :
    (a : ZMod fieldPrime) = x ∧ (b : ZMod fieldPrime) = y := by
  haveI : Fact fieldPrime.Prime := ⟨F.prime⟩
  have hz0 : (Z : ZMod fieldPrime) ≠ 0 := hu.ne_zero
  have hferm : (Z : ZMod fieldPrime) ^ (fieldPrime - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  rw [← ZMod.natCast_eq_natCast_iff'] at hzi ht ha ht' hb
  push_cast at hzi ht ha ht' hb
  have hp : fieldPrime - 1 = (fieldPrime - 2) + 1 := by decide
  have hinv : (zi : ZMod fieldPrime) * Z = 1 := by
    rw [hzi, ← pow_succ, ← hp, hferm]
  constructor
  · rw [ha, ht, hX]
    linear_combination ((x : ZMod fieldPrime) *
      ((zi : ZMod fieldPrime) * (Z : ZMod fieldPrime) + 1)) * hinv
  · rw [hb, ht', ht, hY]
    linear_combination ((y : ZMod fieldPrime) * (((zi : ZMod fieldPrime) * (Z : ZMod fieldPrime)) ^ 2 +
      (zi : ZMod fieldPrime) * (Z : ZMod fieldPrime) + 1)) * hinv

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- A byte points-to holds a valid fraction. -/
theorem w8_valid (l : Loc) (v : w8) (dq : DFrac) : (l ↦{dq} v : IProp GF) ⊢ ⌜✓ dq⌝ := by
  rw [typedPointsto_unseal_eq]
  show (heapPointsto l dq #v ∗ ⌜l ≠ null⌝ : IProp GF) ⊢ _
  iintro ⟨H, -⟩
  iapply heapPointsto_valid $$ H

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- A non-empty byte slice holds a valid fraction. -/
theorem ownSlice_w8_valid (s : GoSlice) (dq : DFrac) (v : w8) (vs : List w8) :
    (s ↦*{dq} (v :: vs) : IProp GF) ⊢ ⌜✓ dq⌝ := by
  iintro Hs
  icases ownSlice_elem_acc 0 v s dq (v :: vs) (le_refl _) rfl $$ Hs with ⟨H, -⟩
  iapply w8_valid $$ H

/-- Exploration: `isOnCurve(fx, fy)`. -/
theorem wpIsOnCurveFn (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
    (fx fy : Loc) (vx vy : secp256k1.v4.FieldVal) (dq : DFrac) :
    {{ (fx ↦{dq} vx ∗ fy ↦{dq} vy : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.isOnCurve [])) (Val #fx)) (Val #fy))
    {{ RET #true; fx ↦{dq} vx ∗ fy ↦{dq} vy }} := by
  wp_start as ⟨Hx, Hy⟩
  try wp_auto
  trace_state
  sorry

/-- `p.ToAffine()` on a representation of an affine point stores its
normalized affine coordinates. -/
theorem wpToAffine (A : SecpArith GF) (B : SecpSchnorrArith GF) (F : SchnorrFacts)
    (p : Loc) (J : secp256k1.v4.JacobianPoint) (x y : Nat) (hJ : JacRep J (.affine x y))
    (hx : x < fieldPrime) (hy : y < fieldPrime) :
    {{ (p ↦ J : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.JacobianPoint.ty) go!"ToAffine"
        #p)) (Val #()))
    {{ RET #(); ∃ X Y Z : secp256k1.v4.FieldVal, p ↦ secp256k1.v4.JacobianPoint.mk X Y Z ∗
        ⌜FvNorm X ∧ FvNorm Y ∧ fvNat X = x ∧ fvNat Y = y⌝ }} := by
  wp_start as Hp
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  obtain ⟨hXn, hYn, hZn, hu, hXe, hYe⟩ := hJ
  try wp_auto
  wp_apply (A.fieldSet zInv_ptr _ _ J.Z' (DFrac.own 1)) $$ [$zInv $Z] as ⟨zInv, Z⟩
  wp_apply (B.fieldInverse zInv_ptr J.Z' (fvMag_mono (by norm_num) (fvNorm_mag hZn)))
    $$ [$zInv] as %zi ⟨zInv, %Hzi⟩
  try wp_auto
  wp_apply (A.fieldSquareVal tempZ_ptr zInv_ptr _ zi (DFrac.own 1)
    (fvMag_mono (by norm_num) Hzi.1)) $$ [$tempZ $zInv] as %t ⟨tempZ, zInv, %Ht⟩
  try wp_auto
  wp_apply (B.fieldMul _ tempZ_ptr J.X' t (DFrac.own 1) (fvMag_mono (by norm_num) (fvNorm_mag hXn))
    (fvMag_mono (by norm_num) Ht.1)) $$ [$X $tempZ] as %a ⟨X, tempZ, %Ha⟩
  try wp_auto
  wp_apply (B.fieldMul tempZ_ptr zInv_ptr t zi (DFrac.own 1) (fvMag_mono (by norm_num) Ht.1)
    (fvMag_mono (by norm_num) Hzi.1)) $$ [$tempZ $zInv] as %t' ⟨tempZ, zInv, %Ht'⟩
  wp_apply (B.fieldMul _ tempZ_ptr J.Y' t' (DFrac.own 1) (fvMag_mono (by norm_num) (fvNorm_mag hYn))
    (fvMag_mono (by norm_num) Ht'.1)) $$ [$Y $tempZ] as %b ⟨Y, tempZ, %Hb⟩
  try wp_auto
  wp_apply (A.fieldSetInt _ J.Z' (W16 1)) $$ [$Z] as %z ⟨Z, %Hz⟩
  try wp_auto
  wp_apply (A.fieldNormalize _ a (fvMag_mono (by norm_num) Ha.1)) $$ [$X] as %a' ⟨X, %Ha'⟩
  try wp_auto
  wp_apply (A.fieldNormalize _ b (fvMag_mono (by norm_num) Hb.1)) $$ [$Y] as %b' ⟨Y, %Hb'⟩
  try wp_auto
  obtain ⟨ea, eb⟩ := toAffine_check F hu hXe hYe Hzi.2 Ht.2 Ha.2 Ht'.2 Hb.2
  have hpos : (fieldPrime : Nat) ≠ 0 := by decide
  rw [ZMod.natCast_eq_natCast_iff'] at ea eb
  iapply HΦ
  iexists a', b', z
  isplitl [X Y Z]
  · iapply jac_combine _ _ Hpn
    iframe
  · ipureintro
    refine ⟨Ha'.1, Hb'.1, ?_, ?_⟩
    · rw [Ha'.2, ea, Nat.mod_eq_of_lt hx]
    · rw [Hb'.2, eb, Nat.mod_eq_of_lt hy]

/-- Exploration: `SerializeCompressed` through the pointer. -/
theorem wpSerComp (A : SecpArith GF) (B : SecpSchnorrArith GF)
    (p : Loc) (k : secp256k1.v4.PublicKey) (dq : DFrac) (hk : FvNorm k.x' ∧ FvNorm k.y') :
    {{ (p ↦{dq} k : IProp GF) }}
      (App (Val #(methods secp256k1.v4.PublicKey.ty go!"SerializeCompressed" #k)) (Val #()))
    {{ (s : GoSlice), RET #s; p ↦{dq} k }} := by
  wp_start as Hp
  try wp_auto
  trace_state
  wp_apply (wpFieldIsOdd _ k.y' (DFrac.own 1) hk.2)
  trace_state
  sorry

variable [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions]

/-- Exploration: btcec's schnorr `ParseSignature`. -/
theorem wpPS (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    (s : GoSlice) (sig : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} sig : IProp GF) }}
      (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature [])) (Val #s))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); s ↦*{dq} sig }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  try wp_auto
  by_cases hlt : sint.Z s.len < sint.Z (W64 64)
  · rw [decide_eq_true hlt]
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
      [interface.mkOk go.int #s.len, interface.mkOk go.int #(W64 64)]
    isplitr
    · ipureintro; rfl
    iintro %args -
    try wp_auto
    wp_apply (B.sprintf _ _) as %str -
    try wp_auto
    trace_state
    sorry
  · sorry

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions] in
/-- The field points-to of a Schnorr signature give back the signature's. -/
theorem ssig_combine (sig : Loc) (sv : github_com.btcsuite.btcd.btcec.v2.schnorr.Signature)
    (dq : DFrac) (h : sig ≠ null) :
    (structFieldRef github_com.btcsuite.btcd.btcec.v2.schnorr.Signature go!"r" sig ↦{dq} sv.r' ∗
      structFieldRef github_com.btcsuite.btcd.btcec.v2.schnorr.Signature go!"s" sig ↦{dq} sv.s' :
      IProp GF) ⊢ sig ↦{dq} sv := by
  iintro ⟨Hr, Hs⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- btcec's schnorr `NewSignature(r, s)` returns a fresh signature holding `r`
normalized and a copy of `s`. -/
theorem wpSchnorrNewSignature (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature.impl]
    (r s : Loc) (vr : secp256k1.v4.FieldVal) (vs : secp256k1.v4.ModNScalar) (dqr dqs : DFrac)
    (hr : FvMag 32 vr) :
    {{ (r ↦{dqr} vr ∗ s ↦{dqs} vs : IProp GF) }}
      (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []))
        (Val #r)) (Val #s))
    {{ (sig : Loc) (vr' : secp256k1.v4.FieldVal), RET #sig; r ↦{dqr} vr ∗ s ↦{dqs} vs ∗
        sig ↦ github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.mk vr' vs ∗
        ⌜FvNorm vr' ∧ fvNat vr' = fvNat vr % fieldPrime⌝ }} := by
  wp_start as ⟨Hr, Hs⟩
  try wp_auto
  ihave %Hsn := typedPointsto_not_null _ _ _ $$ sig
  iStructNamed sig
  wp_apply (A.fieldSet _ r _ vr dqr) $$ [$r $Hr] as ⟨r, Hr⟩
  wp_apply (A.fieldNormalize _ vr hr) $$ [$r] as %vr' ⟨r, %Hvr'⟩
  try wp_auto
  wp_apply (B.scalarSet _ s _ vs dqs) $$ [$s $Hs] as ⟨s, Hs⟩
  try wp_auto
  iapply HΦ $$ %sig_ptr %vr'
  iframe
  isplitl [r s]
  · iapply ssig_combine (sv := github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.mk vr' vs)
      _ _ Hsn
    iframe
  · ipureintro; exact Hvr'

end
end TxscriptSecp
end Perennial
