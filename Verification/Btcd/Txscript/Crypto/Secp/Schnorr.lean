import Txscript.Crypto.Contracts
import Txscript.Crypto.Scalar
import Txscript.Crypto.Secp.KeyParse
import Txscript.Crypto.Secp.FieldBasic
import Txscript.Crypto.Secp.SchnorrHyps
import Mathlib.FieldTheory.Finite.Basic

/-!
  # The Schnorr leaves from btcec and secp256k1/v4

  `scriptcrypto.SchnorrSignatureParse` and `scriptcrypto.SchnorrVerify` are
  proved here from their bodies, btcec's schnorr signature parser and
  verifier, and the contracts of `Arith.lean` and `SchnorrArith.lean`
  (`SchnorrPubKeyParse` is in `KeyParse.lean`).

  The verifier `schnorrVerify` re-parses the x-only key, checks it is on the
  curve (`isOnCurve`, from the field contracts), writes `r` and the key's `x`,
  computes the BIP340 challenge with `chainhash.TaggedHash` (its contract),
  negates it modulo `n`, forms `R = s⋅G + ((n - e) mod n)⋅P` with the group
  contracts, makes Go's infinity test, converts `R` to affine coordinates
  (`ToAffine`, proved from `Inverse`, `SquareVal`, `Mul` and `Normalize`)
  and compares the parity of `y` and `x` with `r`. `SchnorrFacts` turns
  `((n - e) mod n)⋅P` into the specification's `-(e⋅P)`, and `p` prime makes
  `Z^(p-2)` the inverse of `Z`.

  Checked claims:
  * `wpIsOnCurve`, `wpToAffine`, `wpSerializeCompressed`,
    `wpSchnorrSerializePubKey`, `wpSchnorrNewSignature`,
    `wpSchnorrParseSignature`: the helpers, from their bodies.
  * `wpSchnorrVerifyInner`: btcec's `schnorrVerify` returns a nil error
    exactly when `schnorrCore` holds.
  * `wpSchnorrSigVerify`, `wpSchnorrSignatureParseLeaf`,
    `wpSchnorrVerifyLeaf`: `Signature.Verify` and the two leaves.
  * `schnorrSignatureParseContract_of`, `schnorrVerifyContract_of`,
    `schnorrPubKeyParseContract_of`: the leaf contracts from `SecpEcdsaHyps`,
    `SecpSchnorrHyps` and the tagged-hash contract.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open _root_.BtcLean.Btcd.Secp
open github_com.decred.dcrd.dcrec
open github_com.btcsuite.btcd.txscript.v2.internal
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
  have : Fact fieldPrime.Prime := ⟨F.prime⟩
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
    linear_combination ((y : ZMod fieldPrime) *
      (((zi : ZMod fieldPrime) * (Z : ZMod fieldPrime)) ^ 2 +
      (zi : ZMod fieldPrime) * (Z : ZMod fieldPrime) + 1)) * hinv

/-- A lifted point is the affine point with that `x`. -/
theorem liftX_affine {x : Nat} {P : Point} (h : liftX x = some P) : ∃ y, P = .affine x y := by
  unfold liftX liftXWithParity at h
  dsimp only at h
  split_ifs at h
  all_goals exact ⟨_, (Option.some.inj h).symm⟩

/-- The value btcec's `schnorrVerify` decides, on the lifted key `P`, `r`, `s`
and the message. -/
def schnorrCore (P : Point) (r s : Nat) (msg : List UInt8) : Bool :=
  msg.length == 32 && Schnorr.acceptsNonce (Point.add (Point.smul s Point.generator)
    (Point.smul (Schnorr.challenge (bytesOfNat 32 r) P msg) P).neg) r

/-- With the challenge `e` and Go's `(n - e) mod n`, the core of `schnorrVerify`
is the nonce check on `s⋅G + ((n - e) mod n)⋅P`. -/
theorem schnorrCore_eq (F : SchnorrFacts) {x y r s e en : Nat} {msg : List UInt8}
    (hon : (Point.affine x y).OnCurve) (h32 : msg.length = 32)
    (he : e = Schnorr.challenge (bytesOfNat 32 r) (.affine x y) msg)
    (hen : en = (groupOrder - e) % groupOrder) :
    schnorrCore (.affine x y) r s msg = Schnorr.acceptsNonce
      (Point.add (Point.smul s Point.generator) (Point.smul en (.affine x y))) r := by
  have hlt : e < groupOrder := by rw [he, Schnorr.challenge]; exact Nat.mod_lt _ groupOrder_pos
  rw [hen, F.smul_neg hon e hlt]
  simp [schnorrCore, h32, he]

/-- Go's infinity test on a represented point on the curve rejects the nonce. -/
theorem accepts_false_of_test [GooseExts] {J : secp256k1.v4.JacobianPoint} {R : Point} {r : Nat}
    (hJ : JacRep J R) (hR : R.OnCurve)
    (ht : (fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) :
    Schnorr.acceptsNonce R r = false := by
  cases R with
  | infinity => rfl
  | affine x y =>
    obtain ⟨rfl, rfl⟩ := (jacRep_affine_isZero hJ hR.1 hR.2.1).mp ht
    exact absurd hR.2.2 (by decide)

/-- A key that `parseXOnly` rejects fails BIP340 verification. -/
theorem verify_false_of_parse_none {pk msg sig : List UInt8} (h : parseXOnly pk = none) :
    Schnorr.verify pk msg sig = false := by
  unfold Schnorr.verify
  by_cases hl : pk.length = 32
  · have hn : liftX (natOfBytes pk) = none := by simpa [parseXOnly, hl] using h
    simp [hn]
  · simp [hl]

/-- A signature that `schnorrSigParses` rejects fails BIP340 verification. -/
theorem verify_false_of_sig {pk msg sig : List UInt8} (h : ¬schnorrSigParses sig = true) :
    Schnorr.verify pk msg sig = false :=
  Bool.eq_false_iff.mpr (fun hv => h (schnorrSigParses_of_verify hv))

/-- On a parsed key and a parsed signature, BIP340 verification of a message
whose length is tested is `schnorrCore`. -/
theorem verify_eq_core {pk msg sig : List UInt8} {x y : Nat}
    (hP : parseXOnly pk = some (.affine x y)) (hs : schnorrSigParses sig = true) :
    (msg.length == 32 && Schnorr.verify pk msg sig) =
      schnorrCore (.affine x y) (natOfBytes (sig.take 32))
        (natOfBytes (sig.drop 32) % groupOrder) msg := by
  simp only [schnorrSigParses, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨hl, hr⟩, hsn⟩ := hs
  have hpk : pk.length = 32 := by
    by_contra h; rw [parseXOnly_eq_none_of_length_ne h] at hP; cases hP
  have hlift : liftX (natOfBytes pk) = some (.affine x y) := by simpa [parseXOnly, hpk] using hP
  have htake : bytesOfNat 32 (natOfBytes (sig.take 32)) = sig.take 32 := by
    have h := bytesOfNat_natOfBytes (sig.take 32)
    rwa [List.length_take, hl, show min 32 64 = 32 from rfl] at h
  unfold Schnorr.verify schnorrCore
  simp [hpk, hl, hlift, hr, hsn, Nat.mod_eq_of_lt hsn, htake]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

omit [GooseSemantics] [secp256k1.v4.FieldVal.TypeAssumptions]
  [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- A slice over the whole 32-byte array at `l`, from index 0. -/
theorem slice_arrayIndexRef_zero32 (l : Loc) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 32 - W64 0) (W64 32 - W64 0) =
      slice.mk l (W64 32) (W64 32) := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl

omit [GooseSemantics] [secp256k1.v4.FieldVal.TypeAssumptions]
  [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- A byte points-to holds a valid fraction. -/
theorem w8_valid (l : Loc) (v : w8) (dq : DFrac) : (l ↦{dq} v : IProp GF) ⊢ ⌜✓ dq⌝ := by
  rw [typedPointsto_unseal_eq]
  change (heapPointsto l dq #v ∗ ⌜l ≠ null⌝ : IProp GF) ⊢ _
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

/-- `isOnCurve(fx, fy)` on the coordinates of a point on the curve returns true. -/
theorem wpIsOnCurveFn (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
    (fx fy : Loc) (vx vy : secp256k1.v4.FieldVal) (dq : DFrac) (hx : FvNorm vx) (hy : FvNorm vy)
    (hP : (Point.affine (fvNat vx) (fvNat vy)).OnCurve) :
    {{ (fx ↦{dq} vx ∗ fy ↦{dq} vy : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.isOnCurve [])) (Val #fx)) (Val #fy))
    {{ RET #true; fx ↦{dq} vx ∗ fy ↦{dq} vy }} := by
  wp_start as ⟨Hx, Hy⟩
  try wp_auto
  wp_alloc n1 as H1
  try wp_auto
  wp_apply (A.fieldSquareVal n1 _ _ vy dq (fvMag_mono (by norm_num) (fvNorm_mag hy)))
    $$ [$H1 $Hy] as %a1 ⟨H1, Hy, %Ha1⟩
  wp_apply (A.fieldNormalize n1 a1 (fvMag_mono (by norm_num) Ha1.1)) $$ [$H1]
    as %y2 ⟨H1, %Hy2⟩
  try wp_auto
  wp_alloc n2 as H2
  try wp_auto
  wp_apply (A.fieldSquareVal n2 _ _ vx dq (fvMag_mono (by norm_num) (fvNorm_mag hx)))
    $$ [$H2 $Hx] as %a2 ⟨H2, Hx, %Ha2⟩
  wp_apply (B.fieldMul n2 _ a2 vx dq (fvMag_mono (by norm_num) Ha2.1)
    (fvMag_mono (by norm_num) (fvNorm_mag hx))) $$ [$H2 $Hx] as %a3 ⟨H2, Hx, %Ha3⟩
  wp_apply (B.fieldAddInt n2 a3 (W16 7) 2 Ha3.1 (by norm_num)) $$ [$H2] as %a4 ⟨H2, %Ha4⟩
  wp_apply (A.fieldNormalize n2 a4 (fvMag_mono (by norm_num) Ha4.1)) $$ [$H2]
    as %r ⟨H2, %Hr⟩
  try wp_auto
  wp_apply (A.fieldEquals n1 n2 y2 r (DFrac.own 1) (DFrac.own 1) Hy2.1 Hr.1) $$ [$H1 $H2]
    as ⟨H1, H2⟩
  have heq : fvNat y2 = fvNat r :=
    onCurve_check hP.2.2 Ha1.2 Hy2.2 Ha2.2 Ha3.2 (by rw [Ha4.2]; rfl) Hr.2
  simp only [heq, _root_.decide_true]
  try wp_auto
  iapply HΦ
  iframe

/-- `p.IsOnCurve()` on a key representing a point on the curve returns true. -/
theorem wpIsOnCurve (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
    (p : Loc) (k : secp256k1.v4.PublicKey) (P : Point) (dq : DFrac)
    (hk : PubKeyRep k P) (hP : P.OnCurve) :
    {{ (p ↦{dq} k : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.PublicKey.ty) go!"IsOnCurve" #p))
        (Val #()))
    {{ RET #true; p ↦{dq} k }} := by
  wp_start as Hp
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  obtain ⟨hx, hy, rfl⟩ := hk
  try wp_auto
  wp_apply (wpIsOnCurveFn A B _ _ k.x' k.y' dq hx hy hP) $$ [$x $y] as ⟨x, y⟩
  try wp_auto
  iapply HΦ
  iapply pk_combine _ _ _ Hpn
  iframe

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
  wp_apply (wpFieldSet zInv_ptr _ _ J.Z' (DFrac.own 1)) $$ [$zInv $Z] as ⟨zInv, Z⟩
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

omit [secp256k1.v4.JacobianPoint.TypeAssumptions] in
/-- `k.SerializeCompressed()` returns a fresh slice holding the parity tag
(`0x02` or `0x03`) and the 32 big-endian bytes of `x`. -/
theorem wpSerializeCompressed (B : SecpSchnorrArith GF) (k : secp256k1.v4.PublicKey)
    (hx : FvNorm k.x') (hy : FvNorm k.y') :
    {{ (True : IProp GF) }}
      (App (Val #(methods secp256k1.v4.PublicKey.ty go!"SerializeCompressed" #k)) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) ::
        ofU8 (bytesOfNat 32 (fvNat k.x'))) }} := by
  wp_start
  try wp_auto
  simp only [secp256k1.v4.PubKeyFormatCompressedEven, secp256k1.v4.PubKeyFormatCompressedOdd]
  try wp_auto
  iStructNamed p
  try wp_auto
  wp_apply (wpFieldIsOdd _ k.y' (DFrac.own 1) hy) $$ [$y] as y
  wp_join (iprop(format_ptr ↦ (if fvNat k.y' % 2 = 1 then W8 3 else W8 2))) with [format]
    as format
  all_goals first
    | (rw [if_pos Hif]; iframe)
    | (rw [if_neg Hif]; iframe)
    | skip
  icases array_acc (V := w8) b_ptr (sint.Z (W64 0)) (DFrac.own 1) 33
    (zero_val (GoArray w8 33)) (W8 0) (by decide) (by rfl) $$ b with ⟨Hel, Hback⟩
  wp_auto
  ihave b := Hback $$ Hel
  ihave Hsl := slice_array (GF := GF) b_ptr 33 _
    (by simp only [List.length_set]; exact (by decide : (33 : Nat) < 2 ^ 63)) $$ b
  have ha : (array.mk 33 ((zero_val (GoArray w8 33)).arr.set (sint.Z (W64 0)).toNat
      (if fvNat k.y' % 2 = 1 then W8 3 else W8 2)) : GoArray w8 33).arr =
      (if fvNat k.y' % 2 = 1 then W8 3 else W8 2) :: List.replicate 32 (W8 0) := rfl
  rw [ha]
  have e1 : slice.slice (slice.mk b_ptr (W64 33) (W64 33)) w8 (W64 1) (W64 33) =
      slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) b_ptr) (W64 33 - W64 1) (W64 33 - W64 1) := rfl
  have n1 : sint.nat (W64 1) = 1 := rfl
  have n33 : sint.nat (W64 33) = 33 := rfl
  have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 1) (W64 33)
    (slice.mk b_ptr (W64 33) (W64 33)) (DFrac.own 1)
    ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) :: List.replicate 32 (W8 0))
    ⟨by decide, by decide, le_refl _⟩
  rw [e1, n1, n33] at hsplit
  icases hsplit.1 $$ Hsl with ⟨H1, H2, H3⟩
  have hsub : subslice 1 33
      ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) :: List.replicate 32 (W8 0)) =
      List.replicate 32 (W8 0) := rfl
  rw [hsub]
  wp_apply (B.fieldPutBytesUnchecked _ _ k.x' (List.replicate 32 (W8 0)) (DFrac.own 1) hx
    (by simp)) $$ [$x $H2] as ⟨x, H2⟩
  have hlen : (ofU8 (bytesOfNat 32 (fvNat k.x'))).length = 32 := by simp [ofU8]
  rw [show (List.replicate 32 (W8 0)).drop 32 = [] from rfl, List.append_nil]
  have hjoin := ownSlice_slice (GF := GF) (V := w8) (W64 1) (W64 33)
    (slice.mk b_ptr (W64 33) (W64 33)) (DFrac.own 1)
    ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) :: ofU8 (bytesOfNat 32 (fvNat k.x')))
    ⟨by decide, by decide, le_refl _⟩
  rw [e1, n1, n33] at hjoin
  have j1 : ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) ::
      ofU8 (bytesOfNat 32 (fvNat k.x'))).take 1 =
      ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) :: List.replicate 32 (W8 0)).take 1 := by
    simp only [List.take_succ_cons, List.take_zero]
  have j2 : subslice 1 33 ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) ::
      ofU8 (bytesOfNat 32 (fvNat k.x'))) =
      ofU8 (bytesOfNat 32 (fvNat k.x')) := by
    simp only [subslice, List.take_succ_cons, List.take_of_length_le (le_of_eq hlen),
      List.drop_succ_cons, List.drop_zero]
  have j3 : ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) ::
      ofU8 (bytesOfNat 32 (fvNat k.x'))).drop 33 =
      ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) :: List.replicate 32 (W8 0)).drop 33 := by
    simp only [List.drop_succ_cons, List.drop_of_length_le (le_of_eq hlen), List.drop_replicate]
    rfl
  rw [j1, j2, j3] at hjoin
  ihave Hsl := hjoin.2 $$ [H1 H2 H3]
  · iframe
  try wp_auto
  rw [slice_arrayIndexRef_zero33]
  iapply HΦ
  iexact Hsl

omit [secp256k1.v4.JacobianPoint.TypeAssumptions] in
/-- The same through a pointer to the key. -/
theorem wpSerializeCompressedPtr (B : SecpSchnorrArith GF) (p : Loc) (k : secp256k1.v4.PublicKey)
    (dq : DFrac) (hx : FvNorm k.x') (hy : FvNorm k.y') :
    {{ (p ↦{dq} k : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.PublicKey.ty) go!"SerializeCompressed"
        #p)) (Val #()))
    {{ (s : GoSlice), RET #s; p ↦{dq} k ∗ s ↦* ((if fvNat k.y' % 2 = 1 then W8 3 else W8 2) ::
        ofU8 (bytesOfNat 32 (fvNat k.x'))) }} := by
  wp_start as Hp
  try wp_auto
  wp_apply (wpSerializeCompressed B k hx hy) as %sl Hsl
  iapply HΦ
  iframe

variable [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions]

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
  wp_apply (wpFieldSet _ r _ vr dqr) $$ [$r $Hr] as ⟨r, Hr⟩
  wp_apply (A.fieldNormalize _ vr hr) $$ [$r] as %vr' ⟨r, %Hvr'⟩
  try wp_auto
  wp_apply (wpScalarSet _ s _ vs dqs) $$ [$s $Hs] as ⟨s, Hs⟩
  try wp_auto
  iapply HΦ $$ %sig_ptr %vr'
  iframe
  isplitl [r s]
  · iapply ssig_combine (sv := github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.mk vr' vs)
      _ _ Hsn
    iframe
  · ipureintro; exact Hvr'

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions] in
/-- btcec's schnorr `signatureError(kind, desc)` returns an `Error` value. -/
theorem wpSignatureError [secp256k1.v4.schnorr.Error.TypeAssumptions]
    [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    (kind desc : GoString) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []))
        (Val #kind)) (Val #desc))
    {{ (e : secp256k1.v4.schnorr.Error), RET #e; True }} := by
  wp_start
  try wp_auto
  iapply HΦ
  itrivial

/-- What btcec's schnorr `ParseSignature` returns for the bytes `sig`: a nil
error and a fresh signature holding `r` (normalized) and `s mod n` when `sig`
is 64 bytes with `r < p`, else a non-nil error. -/
noncomputable def parsedSchnorrSig (p : Loc) (err : GoInterface) (sig : List UInt8) : IProp GF :=
  if sig.length = 64 ∧ natOfBytes (sig.take 32) < fieldPrime then
    iprop(⌜err = interface.nil⌝ ∗
      ∃ sv : github_com.btcsuite.btcd.btcec.v2.schnorr.Signature, p ↦ sv ∗
        ⌜FvNorm sv.r' ∧ fvNat sv.r' = natOfBytes (sig.take 32) ∧ MsValid sv.s' ∧
          msNat sv.s' = natOfBytes (sig.drop 32) % groupOrder⌝)
  else iprop(⌜err ≠ interface.nil⌝)

/-- btcec's schnorr `ParseSignature(sig)`: `parsedSchnorrSig`. -/
theorem wpSchnorrParseSignature (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [secp256k1.v4.schnorr.Error.TypeAssumptions] [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    (s : GoSlice) (sig : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} sig : IProp GF) }}
      (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature [])) (Val #s))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); s ↦*{dq} sig ∗
        parsedSchnorrSig (GF := GF) p err (toU8 sig) }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have h64 : sint.Z (W64 64) = 64 := rfl
  have hl : (sig.length : Int) = sint.Z s.len := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  try wp_auto
  by_cases hlt : sint.Z s.len < sint.Z (W64 64)
  · have hne : ¬ ((toU8 sig).length = 64 ∧ natOfBytes ((toU8 sig).take 32) < fieldPrime) := by
      rintro ⟨h, -⟩; rw [length_toU8] at h; omega
    rw [decide_eq_true hlt]
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
      [interface.mkOk go.int #s.len, interface.mkOk go.int #(W64 64)]
    isplitr
    · ipureintro; rfl
    iintro %args -
    try wp_auto
    wp_apply (B.sprintf _ _) as %str -
    wp_apply (wpSignatureError _ _) as %e -
    try wp_auto
    iapply HΦ
    iframe
    simp only [parsedSchnorrSig, hne, if_false]
    ipureintro
    simp
  · rw [decide_eq_false hlt]
    try wp_auto
    by_cases hgt : sint.Z (W64 64) < sint.Z s.len
    · have hne : ¬ ((toU8 sig).length = 64 ∧ natOfBytes ((toU8 sig).take 32) < fieldPrime) := by
        rintro ⟨h, -⟩; rw [length_toU8] at h; omega
      rw [decide_eq_true hgt]
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
        [interface.mkOk go.int #s.len, interface.mkOk go.int #(W64 64)]
      isplitr
      · ipureintro; rfl
      iintro %args -
      try wp_auto
      wp_apply (B.sprintf _ _) as %str -
      wp_apply (wpSignatureError _ _) as %e -
      try wp_auto
      iapply HΦ
      iframe
      simp only [parsedSchnorrSig, hne, if_false]
      ipureintro
      simp
    · rw [decide_eq_false hgt]
      have h64' : sig.length = 64 := by omega
      have hs64 : sint.Z s.len = 64 := by omega
      have z0 : sint.Z (W64 0) = 0 := rfl
      have z32 : sint.Z (W64 32) = 32 := rfl
      have n0 : sint.nat (W64 0) = 0 := rfl
      have n32 : sint.nat (W64 32) = 32 := rfl
      have htk : toU8 (sig.take 32) = (toU8 sig).take 32 := by simp [toU8, List.map_take]
      have hdr : toU8 (sig.drop 32) = (toU8 sig).drop 32 := by simp [toU8, List.map_drop]
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by omega⟩)]
      have hsp := ownSlice_slice (GF := GF) (V := w8) (W64 0) (W64 32) s dq sig
        ⟨by decide, by decide, by omega⟩
      rw [n0, n32] at hsp
      icases hsp.1 $$ Hs with ⟨Hs1, Hs2, Hs3⟩
      wp_apply (B.fieldSetByteSlice r_ptr _ _ _ dq) $$ [$r $Hs2] as %vr ⟨r, Hs2, %Hvr⟩
      ihave Hs := hsp.2 $$ [Hs1 Hs2 Hs3]
      · iframe
      have ht : (subslice 0 32 sig).take 32 = sig.take 32 := by simp [subslice]
      rw [ht] at Hvr
      try rw [ht]
      by_cases hov : fieldPrime ≤ natOfBytes (toU8 (sig.take 32))
      · rw [decide_eq_true hov]
        try wp_auto
        wp_apply (wpSignatureError _ _) as %e -
        try wp_auto
        have hne : ¬ ((toU8 sig).length = 64 ∧ natOfBytes ((toU8 sig).take 32) < fieldPrime) := by
          rintro ⟨-, h⟩; rw [← htk] at h; omega
        iapply HΦ
        iframe
        simp only [parsedSchnorrSig, hne, if_false]
        ipureintro
        simp
      · rw [decide_eq_false hov]
        obtain ⟨hvr1, hvr2⟩ := Hvr (Nat.lt_of_not_le hov)
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, by omega⟩)]
        have hsp2 := ownSlice_slice (GF := GF) (V := w8) (W64 32) (W64 64) s dq sig
          ⟨by omega, by omega, by omega⟩
        have n64 : sint.nat (W64 64) = 64 := rfl
        rw [n32, n64] at hsp2
        icases hsp2.1 $$ Hs with ⟨Hs1, Hs2, Hs3⟩
        wp_apply (A.scalarSetByteSlice s_ptr _ _ _ dq) $$ [$s $Hs2] as %vs ⟨s, Hs2, %Hvs⟩
        ihave Hs := hsp2.2 $$ [Hs1 Hs2 Hs3]
        · iframe
        try wp_auto
        wp_apply (wpSchnorrNewSignature A B r_ptr s_ptr vr vs (DFrac.own 1) (DFrac.own 1)
          (fvMag_mono (by norm_num) (fvNorm_mag hvr1))) $$ [$r $s] as %sp %vr' ⟨r, s, Hsp, %Hvr'⟩
        try wp_auto
        have hpos : (toU8 sig).length = 64 ∧ natOfBytes ((toU8 sig).take 32) < fieldPrime :=
          ⟨by simp [h64'], by rw [← htk]; omega⟩
        have hsub2 : (subslice 32 64 sig).take 32 = sig.drop 32 := by
          simp [subslice, List.take_of_length_le, h64']
        iapply HΦ
        iframe
        rw [parsedSchnorrSig, if_pos hpos]
        isplitr
        · ipureintro; rfl
        iexists _
        iframe
        ipureintro
        refine ⟨Hvr'.1, ?_, Hvs.1, ?_⟩
        · rw [Hvr'.2, hvr2, Nat.mod_eq_of_lt (by omega), htk]
        · rw [Hvs.2, hsub2, hdr]


omit [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions] in
/-- btcec's `ScalarBaseMultNonConst` is secp256k1/v4's. -/
theorem wpBtcecScalarBaseMult (G : SecpGroup GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
    (k r : Loc) (vk : secp256k1.v4.ModNScalar) (J0 : secp256k1.v4.JacobianPoint) (dq : DFrac)
    (hk : MsValid vk) :
    {{ (k ↦{dq} vk ∗ r ↦ J0 : IProp GF) }}
      (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []))
        (Val #k)) (Val #r))
    {{ (J : secp256k1.v4.JacobianPoint), RET #(); k ↦{dq} vk ∗ r ↦ J ∗
        ⌜JacRep J (Point.smul (msNat vk) Point.generator)⌝ }} := by
  wp_start as ⟨Hk, Hr⟩
  try wp_auto
  wp_apply (G.scalarBaseMult k r vk J0 dq hk) $$ [$Hk $Hr] as %J ⟨Hk, Hr, %HJ⟩
  try wp_auto
  iapply HΦ
  iframe
  ipureintro; exact HJ

omit [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions] in
/-- btcec's `ScalarMultNonConst` is secp256k1/v4's. -/
theorem wpBtcecScalarMult (G : SecpGroup GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst.impl]
    (k q r : Loc) (vk : secp256k1.v4.ModNScalar) (JQ J0 : secp256k1.v4.JacobianPoint)
    (x y : Nat) (dq dq' : DFrac)
    (hk : MsValid vk) (hQ : JacRep JQ (.affine x y)) (hon : (Point.affine x y).OnCurve) :
    {{ (k ↦{dq} vk ∗ q ↦{dq'} JQ ∗ r ↦ J0 : IProp GF) }}
      (App (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst []))
        (Val #k)) (Val #q)) (Val #r))
    {{ (J : secp256k1.v4.JacobianPoint), RET #(); k ↦{dq} vk ∗ q ↦{dq'} JQ ∗ r ↦ J ∗
        ⌜JacRep J (Point.smul (msNat vk) (.affine x y))⌝ }} := by
  wp_start as ⟨Hk, Hq, Hr⟩
  try wp_auto
  wp_apply (G.scalarMult k q r vk JQ J0 x y dq dq' hk hQ hon) $$ [$Hk $Hq $Hr]
    as %J ⟨Hk, Hq, Hr, %HJ⟩
  try wp_auto
  iapply HΦ
  iframe
  ipureintro; exact HJ

omit [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions] in
/-- btcec's `AddNonConst` is secp256k1/v4's. -/
theorem wpBtcecAddNonConst (G : SecpGroup GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
      github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
    (p₁ p₂ r : Loc) (J₁ J₂ J0 : secp256k1.v4.JacobianPoint) (P₁ P₂ : Point) (dq₁ dq₂ : DFrac)
    (h₁ : JacRep J₁ P₁) (h₂ : JacRep J₂ P₂) (o₁ : P₁.OnCurve) (o₂ : P₂.OnCurve) :
    {{ (p₁ ↦{dq₁} J₁ ∗ p₂ ↦{dq₂} J₂ ∗ r ↦ J0 : IProp GF) }}
      (App (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.AddNonConst []))
        (Val #p₁)) (Val #p₂)) (Val #r))
    {{ (J : secp256k1.v4.JacobianPoint), RET #(); p₁ ↦{dq₁} J₁ ∗ p₂ ↦{dq₂} J₂ ∗ r ↦ J ∗
        ⌜JacRep J (Point.add P₁ P₂)⌝ }} := by
  wp_start as ⟨H1, H2, Hr⟩
  try wp_auto
  wp_apply (G.addNonConst p₁ p₂ r J₁ J₂ J0 P₁ P₂ dq₁ dq₂ h₁ h₂ o₁ o₂) $$ [$H1 $H2 $Hr]
    as %J ⟨H1, H2, Hr, %HJ⟩
  try wp_auto
  iapply HΦ
  iframe
  ipureintro; exact HJ

omit [github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] in
/-- btcec's schnorr `SerializePubKey(pub)` returns a fresh slice holding the
32 big-endian bytes of the key's `x`. -/
theorem wpSchnorrSerializePubKey (B : SecpSchnorrArith GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
    (p : Loc) (k : secp256k1.v4.PublicKey) (dq : DFrac) (hx : FvNorm k.x') (hy : FvNorm k.y') :
    {{ (p ↦{dq} k : IProp GF) }}
      (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey [])) (Val #p))
    {{ (s : GoSlice), RET #s; p ↦{dq} k ∗ s ↦* ofU8 (bytesOfNat 32 (fvNat k.x')) }} := by
  wp_start as Hp
  try wp_auto
  wp_apply (wpSerializeCompressedPtr B p k dq hx hy) $$ [$Hp] as %sl ⟨Hp, Hsl⟩
  ihave %Hl := ownSlice_len $$ Hsl
  ihave %Hw := ownSlice_wf $$ Hsl
  try wp_auto
  have hlen32 : (ofU8 (bytesOfNat 32 (fvNat k.x'))).length = 32 := by simp [ofU8]
  generalize (if fvNat k.y' % 2 = 1 then W8 3 else W8 2) = fb at Hl
  have hn : sint.nat sl.len = 33 := by rw [← Hl.1]; simp [hlen32]
  have hlen : sint.Z sl.len = 33 := by
    have h2 := Hl.2; have h3 : (sint.Z sl.len).toNat = 33 := hn; omega
  have z1 : sint.Z (W64 1) = 1 := rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by omega, Hw.2⟩)]
  have hsp := ownSlice_slice (GF := GF) (V := w8) (W64 1) sl.len sl (DFrac.own 1)
    (fb :: ofU8 (bytesOfNat 32 (fvNat k.x'))) ⟨by decide, by omega, le_refl _⟩
  have hs : subslice (sint.nat (W64 1)) (sint.nat sl.len)
      (fb :: ofU8 (bytesOfNat 32 (fvNat k.x'))) = ofU8 (bytesOfNat 32 (fvNat k.x')) := by
    rw [hn, show sint.nat (W64 1) = 1 from rfl]
    simp only [subslice, List.take_succ_cons, List.take_of_length_le (le_of_eq hlen32),
      List.drop_succ_cons, List.drop_zero]
  rw [hs] at hsp
  icases hsp.1 $$ Hsl with ⟨-, H2, -⟩
  try wp_auto
  iapply HΦ
  iframe

set_option maxHeartbeats 4000000 in
-- The proof symbolically executes the whole verifier, about forty calls, in one goal.
/-- btcec's `schnorrVerify(sig, hash, pubKeyBytes)`, on a signature with `r`
normalized and `s` a scalar and the 32-byte encoding of `x` with `liftX x = P`,
returns a nil error exactly when `schnorrCore P r s hash` holds. -/
theorem wpSchnorrVerifyInner (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    [FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
    (CF : CurveFacts) (F : SchnorrFacts) (Hp : ParsePubKeyContract GF)
    (Ht : ChainhashTaggedHashContract GF)
    [secp256k1.v4.schnorr.Error.TypeAssumptions] [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
    [github_com.btcsuite.btcd.chainhash.v2.Hash.TypeAssumptions]
    [secp256k1.v4.ecdsa.Signature.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
      github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify []
      github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    (sp : Loc) (sv : github_com.btcsuite.btcd.btcec.v2.schnorr.Signature) (sh spk stag : GoSlice)
    (hash : List w8) (x : Nat) (P : Point) (dqs dqh dqk : DFrac)
    (hr : FvNorm sv.r') (hsv : MsValid sv.s') (hP : liftX x = some P) :
    {{ (sp ↦{dqs} sv ∗ sh ↦*{dqh} hash ∗ spk ↦*{dqk} ofU8 (bytesOfNat 32 x) ∗
        globalAddr github_com.btcsuite.btcd.chainhash.v2.TagBIP0340Challenge ↦□ stag ∗
        stag ↦*□ ofU8 "BIP0340/challenge".toUTF8.toList : IProp GF) }}
      (App (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify []))
        (Val #sp)) (Val #sh)) (Val #spk))
    {{ (err : GoInterface), RET #err; sp ↦{dqs} sv ∗ sh ↦*{dqh} hash ∗
        spk ↦*{dqk} ofU8 (bytesOfNat 32 x) ∗
        ⌜err = interface.nil ↔
          schnorrCore P (fvNat sv.r') (msNat sv.s') (toU8 hash) = true⌝ }} := by
  wp_start as ⟨Hsig, Hh, Hk, #Hg, #Htag⟩
  ihave %Hhl := ownSlice_len $$ Hh
  obtain ⟨y, rfl⟩ := liftX_affine hP
  have hPon := liftX_onCurve hP
  have hx : x < fieldPrime := hPon.1
  try wp_auto
  by_cases h32 : hash.length = 32
  swap
  · have hne : sh.len ≠ W64 32 := by intro h; apply h32; rw [Hhl.1, h]; rfl
    simp only [hne, decide_false, Bool.not_false]
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
      [interface.mkOk go.int #sh.len, interface.mkOk go.int #(W64 32)]
    isplitr
    · ipureintro; rfl
    iintro %args -
    try wp_auto
    wp_apply (B.sprintf _ _) as %str -
    wp_apply (wpSignatureError _ _) as %e -
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [schnorrCore, h32]
  have heq : sh.len = W64 32 := by have h1 := Hhl.1; rw [h32] at h1; word
  simp only [heq, decide_true, Bool.not_true]
  try wp_auto
  wp_apply (wpSchnorrParsePubKey Hp B.errorf spk _ dqk) $$ [$Hk] as %key %err ⟨Hk, Hkey⟩
  have hpx : parseXOnly (toU8 (ofU8 (bytesOfNat 32 x))) = some (.affine x y) := by
    rw [toU8_ofU8, parseXOnly, if_pos (by simp),
      natOfBytes_bytesOfNat (lt_trans hx (by decide)), hP]
  simp only [parsedXKey, hpx]
  icases Hkey with ⟨%Herr, %k2, Hk2, %hk2⟩
  subst Herr
  try wp_auto
  wp_apply (wpIsOnCurve A B key k2 (.affine x y) (DFrac.own 1) hk2 hPon) $$ [$Hk2] as Hk2
  try wp_auto
  ihave %Hsn := typedPointsto_not_null _ _ _ $$ Hsig
  iStructNamed Hsig
  try wp_auto
  rw [slice_arrayIndexRef_zero32]
  ihave HrB := slice_array (GF := GF) rBytes_ptr 32 (zero_val (GoArray w8 32)) (by decide) $$ rBytes
  wp_apply (B.fieldPutBytesUnchecked _ _ sv.r' (zero_val (GoArray w8 32)).arr dqs hr (by decide))
    $$ [$r $HrB] as ⟨r, HrB⟩
  rw [show List.drop 32 (List.replicate 32 (zero_val w8)) = [] from by simp, List.append_nil]
  try wp_auto
  wp_apply (wpSchnorrSerializePubKey B key k2 (DFrac.own 1) hk2.1 hk2.2.1) $$ [$Hk2]
    as %pB ⟨Hk2, HpB⟩
  try wp_auto
  rw [slice_arrayIndexRef_zero32]
  wp_apply wp_slice_literal (V := GoSlice) [slice.mk rBytes_ptr (W64 32) (W64 32), pB, sh]
  isplitr
  · ipureintro; rfl
  iintro %msgs ⟨Hmsgs, -⟩
  try wp_auto
  obtain ⟨h0, hs, rfl⟩ := List.exists_cons_of_length_eq_add_one h32
  ihave %Hv := ownSlice_w8_valid sh dqh h0 hs $$ Hh
  imod (ownSlice_update_to_dfrac dqh _ _ Hv) $$ HrB with HrB
  imod (ownSlice_update_to_dfrac dqh _ _ Hv) $$ HpB with HpB
  wp_apply (Ht stag _ (ofU8 "BIP0340/challenge".toUTF8.toList)
    [slice.mk rBytes_ptr (W64 32) (W64 32), pB, sh]
    [ofU8 (bytesOfNat 32 (fvNat sv.r')), ofU8 (bytesOfNat 32 (fvNat k2.x')), h0 :: hs]
    DFrac.discard (DFrac.own 1) dqh (by simp only [List.length_cons, List.length_nil]))
    $$ [Htag Hmsgs HrB HpB Hh] as %cp ⟨Hc, -, -, Hm⟩
  · simp only [List.zip_cons_cons, List.zip_nil_right]
    iframe
    isplitl []
    · iexact Htag
    · iapply BigSepL.bigSepL_nil.2
      itrivial
  icases Hm with ⟨-, -, Hh, -⟩
  try wp_auto
  wp_apply (A.scalarSetBytes e_ptr cp _ _ (DFrac.own 1)
    (by simp [ofU8, taggedHashBytes, Sha256.sha256_length])) $$ [$e $Hc] as %ev ⟨e, Hc, %Hev⟩
  wp_apply (B.scalarNegate e_ptr ev Hev.1) $$ [$e] as %en ⟨e, %Hen⟩
  try wp_auto
  wp_apply (wpAsJacobian A key P_ptr k2 _ (DFrac.own 1)) $$ [$Hk2 $P] as ⟨Hk2, %zQ, P, %HzQ⟩
  have hJQ := jacRep_of_pubKey hk2 HzQ.1 HzQ.2
  try wp_auto
  wp_apply (wpBtcecScalarBaseMult G _ sG_ptr sv.s' _ dqs hsv) $$ [$s $sG] as %J1 ⟨s, sG, %HJ1⟩
  wp_apply (wpBtcecScalarMult G e_ptr P_ptr eP_ptr en _ _ x y (DFrac.own 1) (DFrac.own 1) Hen.1
    hJQ hPon) $$ [$e $P $eP] as %J2 ⟨e, P, eP, %HJ2⟩
  have hon1 := smul_onCurve CF Point.generator_onCurve (msNat sv.s')
  have hon2 := smul_onCurve CF hPon (msNat en)
  wp_apply (wpBtcecAddNonConst G sG_ptr eP_ptr R_ptr J1 J2 _ _ _ (DFrac.own 1) (DFrac.own 1)
    HJ1 HJ2 hon1 hon2) $$ [$sG $eP $R] as %J ⟨sG, eP, R, %HJ⟩
  have hRon := CF.add_onCurve hon1 hon2
  have HJn := jacRep_norm HJ
  have hxk : fvNat k2.x' = x := (Point.affine.inj hk2.2.2).1.symm
  have hch : msNat ev = Schnorr.challenge (bytesOfNat 32 (fvNat sv.r')) (.affine x y)
      (toU8 (h0 :: hs)) := by
    rw [Hev.2, toU8_ofU8, Schnorr.challenge, taggedHash_eq_taggedHashBytes, toU8_ofU8]
    simp only [serializeXOnly, hxk, List.flatten_cons, List.flatten_nil, List.append_nil,
      toU8_append, toU8_ofU8, List.append_assoc]
  have hcoreR := schnorrCore_eq F (r := fvNat sv.r') (s := msNat sv.s') hPon
    (by rw [length_toU8]; exact h32) hch Hen.2
  ihave %HRn := typedPointsto_not_null _ _ _ $$ R
  iStructNamedPrefix R "R"
  try wp_auto
  wp_apply (A.fieldIsZero _ J.X' (DFrac.own 1) HJn.1) $$ [$RX] as RX
  by_cases hx0 : fvNat J.X' = 0
  · simp only [hx0, _root_.decide_true]
    try wp_auto
    wp_apply (A.fieldIsZero _ J.Y' (DFrac.own 1) HJn.2.1) $$ [$RY] as RY
    by_cases hy0 : fvNat J.Y' = 0
    · simp only [hy0, _root_.decide_true]
      try wp_auto
      wp_apply (wpSignatureError _ _) as %err -
      try wp_auto
      iapply HΦ
      isplitl [r s]
      · iapply ssig_combine _ _ _ Hsn
        iframe
      iframe
      ipureintro
      rw [hcoreR, accepts_false_of_test HJ hRon (Or.inl ⟨hx0, hy0⟩)]
      simp
    · simp only [hy0, _root_.decide_false]
      try wp_auto
      wp_apply (A.fieldIsZero _ J.Z' (DFrac.own 1) HJn.2.2) $$ [$RZ] as RZ
      by_cases hz0 : fvNat J.Z' = 0
      · simp only [hz0, _root_.decide_true]
        try wp_auto
        wp_apply (wpSignatureError _ _) as %err -
        try wp_auto
        iapply HΦ
        isplitl [r s]
        · iapply ssig_combine _ _ _ Hsn
          iframe
        iframe
        ipureintro
        rw [hcoreR, accepts_false_of_test HJ hRon (Or.inr hz0)]
        simp
      · simp only [hz0, _root_.decide_false]
        try wp_auto
        have ht : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) :=
          fun h => h.elim (fun h' => hy0 h'.2) hz0
        obtain ⟨xR, yR, hRxy, -, -, -⟩ := affine_of_not_test HJ hRon ht
        rw [hRxy] at HJ hRon hcoreR
        ihave R := jac_combine R_ptr J HRn $$ [RX RY RZ]
        · iframe
        wp_apply (wpToAffine A B F R_ptr J xR yR HJ hRon.1 hRon.2.1) $$ [$R]
          as ⟨%X, %Y, %Z, R, %HXY⟩
        iStructNamedPrefix R "R"
        try wp_auto
        wp_apply (wpFieldIsOdd _ Y (DFrac.own 1) HXY.2.1) $$ [$RY] as RY
        obtain ⟨hXn, -, hX, hY⟩ := HXY
        by_cases hodd : fvNat Y % 2 = 1
        · simp only [hodd, _root_.decide_true]
          try wp_auto
          wp_apply (wpSignatureError _ _) as %err -
          try wp_auto
          iapply HΦ
          isplitl [r s]
          · iapply ssig_combine _ _ _ Hsn
            iframe
          iframe
          ipureintro
          rw [hcoreR]
          rw [hY] at hodd
          simp [Schnorr.acceptsNonce, hodd]
        · simp only [hodd, _root_.decide_false]
          try wp_auto
          wp_apply (A.fieldEquals _ _ sv.r' X dqs (DFrac.own 1) hr hXn) $$ [$r $RX] as ⟨r, RX⟩
          rw [hX, hY] at *
          by_cases heqx : fvNat sv.r' = xR
          · simp only [heqx, _root_.decide_true]
            try wp_auto
            iapply HΦ
            isplitl [r s]
            · iapply ssig_combine _ _ _ Hsn
              iframe
            iframe
            ipureintro
            rw [← heqx, hcoreR]
            simp [Schnorr.acceptsNonce, heqx, Nat.mod_two_ne_one.mp hodd]
          · simp only [heqx, _root_.decide_false]
            try wp_auto
            wp_apply (wpSignatureError _ _) as %err -
            try wp_auto
            iapply HΦ
            isplitl [r s]
            · iapply ssig_combine _ _ _ Hsn
              iframe
            iframe
            ipureintro
            rw [hcoreR]
            simp [Schnorr.acceptsNonce, Ne.symm heqx]
  · simp only [hx0, _root_.decide_false]
    try wp_auto
    wp_apply (A.fieldIsZero _ J.Z' (DFrac.own 1) HJn.2.2) $$ [$RZ] as RZ
    by_cases hz0 : fvNat J.Z' = 0
    · simp only [hz0, _root_.decide_true]
      try wp_auto
      wp_apply (wpSignatureError _ _) as %err -
      try wp_auto
      iapply HΦ
      isplitl [r s]
      · iapply ssig_combine _ _ _ Hsn
        iframe
      iframe
      ipureintro
      rw [hcoreR, accepts_false_of_test HJ hRon (Or.inr hz0)]
      simp
    · simp only [hz0, _root_.decide_false]
      try wp_auto
      have ht : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) :=
        fun h => h.elim (fun h' => hx0 h'.1) hz0
      obtain ⟨xR, yR, hRxy, -, -, -⟩ := affine_of_not_test HJ hRon ht
      rw [hRxy] at HJ hRon hcoreR
      ihave R := jac_combine R_ptr J HRn $$ [RX RY RZ]
      · iframe
      wp_apply (wpToAffine A B F R_ptr J xR yR HJ hRon.1 hRon.2.1) $$ [$R]
          as ⟨%X, %Y, %Z, R, %HXY⟩
      iStructNamedPrefix R "R"
      try wp_auto
      wp_apply (wpFieldIsOdd _ Y (DFrac.own 1) HXY.2.1) $$ [$RY] as RY
      obtain ⟨hXn, -, hX, hY⟩ := HXY
      by_cases hodd : fvNat Y % 2 = 1
      · simp only [hodd, _root_.decide_true]
        try wp_auto
        wp_apply (wpSignatureError _ _) as %err -
        try wp_auto
        iapply HΦ
        isplitl [r s]
        · iapply ssig_combine _ _ _ Hsn
          iframe
        iframe
        ipureintro
        rw [hcoreR]
        rw [hY] at hodd
        simp [Schnorr.acceptsNonce, hodd]
      · simp only [hodd, _root_.decide_false]
        try wp_auto
        wp_apply (A.fieldEquals _ _ sv.r' X dqs (DFrac.own 1) hr hXn) $$ [$r $RX] as ⟨r, RX⟩
        rw [hX, hY] at *
        by_cases heqx : fvNat sv.r' = xR
        · simp only [heqx, _root_.decide_true]
          try wp_auto
          iapply HΦ
          isplitl [r s]
          · iapply ssig_combine _ _ _ Hsn
            iframe
          iframe
          ipureintro
          rw [← heqx, hcoreR]
          simp [Schnorr.acceptsNonce, heqx, Nat.mod_two_ne_one.mp hodd]
        · simp only [heqx, _root_.decide_false]
          try wp_auto
          wp_apply (wpSignatureError _ _) as %err -
          try wp_auto
          iapply HΦ
          isplitl [r s]
          · iapply ssig_combine _ _ _ Hsn
            iframe
          iframe
          ipureintro
          rw [hcoreR]
          simp [Schnorr.acceptsNonce, Ne.symm heqx]


/-- btcec's schnorr `Signature.Verify(hash, pubKey)` returns `schnorrCore` on the
key's point. -/
theorem wpSchnorrSigVerify (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    (CF : CurveFacts) (F : SchnorrFacts) (Hp : ParsePubKeyContract GF)
    (Ht : ChainhashTaggedHashContract GF)
    [secp256k1.v4.schnorr.Error.TypeAssumptions] [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
    [github_com.btcsuite.btcd.chainhash.v2.Hash.TypeAssumptions]
    [secp256k1.v4.ecdsa.Signature.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
      github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify []
      github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    [FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
    (sp : Loc) (sv : github_com.btcsuite.btcd.btcec.v2.schnorr.Signature) (sh stag : GoSlice)
    (hash : List w8) (pk : Loc) (k : secp256k1.v4.PublicKey) (x y : Nat) (dqs dqh dqk : DFrac)
    (hr : FvNorm sv.r') (hsv : MsValid sv.s') (hk : PubKeyRep k (.affine x y))
    (hP : liftX x = some (.affine x y)) :
    {{ (sp ↦{dqs} sv ∗ sh ↦*{dqh} hash ∗ pk ↦{dqk} k ∗
        globalAddr github_com.btcsuite.btcd.chainhash.v2.TagBIP0340Challenge ↦□ stag ∗
        stag ↦*□ ofU8 "BIP0340/challenge".toUTF8.toList : IProp GF) }}
      (App (App (Val #(methods (go.GoType.PointerType
        github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.ty) go!"Verify" #sp)) (Val #sh))
        (Val #pk))
    {{ RET #(schnorrCore (.affine x y) (fvNat sv.r') (msNat sv.s') (toU8 hash));
        sp ↦{dqs} sv ∗ sh ↦*{dqh} hash ∗ pk ↦{dqk} k }} := by
  wp_start as ⟨Hsig, Hh, Hk, #Hg, #Htag⟩
  try wp_auto
  wp_apply (wpSchnorrSerializePubKey B pk k dqk hk.1 hk.2.1) $$ [$Hk] as %pB ⟨Hk, HpB⟩
  try wp_auto
  have hxk : fvNat k.x' = x := (Point.affine.inj hk.2.2).1.symm
  rw [hxk]
  wp_apply (wpSchnorrVerifyInner A B G CF F Hp Ht sp sv sh pB stag hash x _ dqs dqh (DFrac.own 1)
    hr hsv hP) $$ [Hsig Hh HpB] as %err ⟨Hsig, Hh, -, %Herr⟩
  · iframe
    try (isplitl [] <;> first | iexact Hg | iexact Htag)
  generalize schnorrCore (.affine x y) (fvNat sv.r') (msNat sv.s') (toU8 hash) = b at Herr ⊢
  cases err with
  | nil =>
    obtain rfl : b = true := Herr.1 rfl
    try wp_auto
    iapply HΦ
    iframe
  | ok i =>
    obtain rfl : b = false := by
      cases b
      · rfl
      · exact absurd (Herr.2 rfl) (by simp)
    try wp_auto
    iapply HΦ
    iframe


/-- `scriptcrypto.SchnorrSignatureParse` returns a nil error exactly when
`schnorrSigParses` holds, given the package variables it reads. -/
theorem wpSchnorrSignatureParseLeaf (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [secp256k1.v4.schnorr.Error.TypeAssumptions] [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
    [FuncUnfold scriptcrypto.SchnorrSignatureParse []
      scriptcrypto.SchnorrSignatureParse.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder []
      scriptcrypto.ScalarBelowOrder.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    (ev : secp256k1.v4.schnorr.Error) (s : GoSlice) (sig : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} sig ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.errSchnorrSTooBig ↦□ ev :
        IProp GF) }}
      (App (Val #(functions scriptcrypto.SchnorrSignatureParse
        [])) (Val #s))
    {{ (err : GoInterface), RET #err; s ↦*{dq} sig ∗
        ⌜err = interface.nil ↔ schnorrSigParses (toU8 sig) = true⌝ }} := by
  wp_start as ⟨Hs, #Hgo, #Hev⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  try wp_auto
  wp_apply (wpSchnorrParseSignature A B s sig dq) $$ [$Hs] as %p %err ⟨Hs, Hp⟩
  by_cases hpar : (toU8 sig).length = 64 ∧ natOfBytes ((toU8 sig).take 32) < fieldPrime
  swap
  · rw [parsedSchnorrSig, if_neg hpar]
    icases Hp with %Herr
    have hf : ¬schnorrSigParses (toU8 sig) = true := by
      intro h; apply hpar
      simp only [schnorrSigParses, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2⟩
    cases err with
    | nil => exact absurd rfl Herr
    | ok i =>
      try wp_auto
      iapply HΦ
      iframe
      ipureintro
      simp [hf]
  rw [parsedSchnorrSig, if_pos hpar]
  icases Hp with ⟨%Herr, -⟩
  subst Herr
  try wp_auto
  have h64 : sig.length = 64 := by simpa using hpar.1
  have hs64 : sint.Z s.len = 64 := by
    have h1 := Hlen.1; have h2 := Hlen.2; rw [h64] at h1
    have h3 : (sint.Z s.len).toNat = 64 := h1.symm
    omega
  have z32 : sint.Z (W64 32) = 32 := rfl
  have z64 : sint.Z (W64 64) = 64 := rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, by omega⟩)]
  have hsp := ownSlice_slice (GF := GF) (V := w8) (W64 32) (W64 64) s dq sig
    ⟨by omega, by omega, by omega⟩
  rw [show sint.nat (W64 32) = 32 from rfl, show sint.nat (W64 64) = 64 from rfl] at hsp
  icases hsp.1 $$ Hs with ⟨Hs1, Hs2, Hs3⟩
  wp_apply (TxscriptCrypto.wpScalarBelowOrder _ _ dq) $$ [$Hs2 $Hgo] as Hs2
  ihave Hs := hsp.2 $$ [Hs1 Hs2 Hs3]
  · iframe
  have hsub : subslice 32 64 sig = sig.drop 32 := by
    simp [subslice, List.take_of_length_le, h64]
  rw [hsub]
  have hdr : toU8 (sig.drop 32) = (toU8 sig).drop 32 := by simp [toU8, List.map_drop]
  have hpars : schnorrSigParses (toU8 sig) = scalarBelowOrder (toU8 (sig.drop 32)) := by
    rw [hdr]
    simp [schnorrSigParses, scalarBelowOrder, hpar.1, hpar.2]
  cases hb : scalarBelowOrder (toU8 (sig.drop 32))
  · try wp_auto
    iapply HΦ
    iframe
    ipureintro
    rw [hpars, hb]; simp
  · try wp_auto
    iapply HΦ
    iframe
    ipureintro
    rw [hpars, hb]; simp

/-- `scriptcrypto.SchnorrVerify` returns whether the hash is 32 bytes and BIP340
verification accepts, given the package variables the path reads. -/
theorem wpSchnorrVerifyLeaf (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    (CF : CurveFacts) (F : SchnorrFacts) (Hp : ParsePubKeyContract GF)
    (Ht : ChainhashTaggedHashContract GF)
    [secp256k1.v4.schnorr.Error.TypeAssumptions] [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
    [github_com.btcsuite.btcd.chainhash.v2.Hash.TypeAssumptions]
    [secp256k1.v4.ecdsa.Signature.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
      github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify []
      github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
      github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
    [FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
    [FuncUnfold scriptcrypto.SchnorrVerify []
      scriptcrypto.SchnorrVerify.impl]
    [FuncUnfold scriptcrypto.SchnorrSignatureParse []
      scriptcrypto.SchnorrSignatureParse.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder []
      scriptcrypto.ScalarBelowOrder.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature.impl]
    (ev : secp256k1.v4.schnorr.Error) (stag : GoSlice)
    (spk ssig shash : GoSlice) (pubKey sig hash : List w8) (dq : DFrac) :
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.errSchnorrSTooBig ↦□ ev ∗
        globalAddr github_com.btcsuite.btcd.chainhash.v2.TagBIP0340Challenge ↦□ stag ∗
        stag ↦*□ ofU8 "BIP0340/challenge".toUTF8.toList : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.SchnorrVerify
        [])) (Val #spk)) (Val #ssig)) (Val #shash))
    {{ RET #(hash.length == 32 && Schnorr.verify (toU8 pubKey) (toU8 hash) (toU8 sig));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }} := by
  wp_start as ⟨Hk, Hs, Hh, #Hgo, #Hev, #Hg, #Htag⟩
  try wp_auto
  wp_apply (wpSchnorrParsePubKey Hp B.errorf spk pubKey dq) $$ [$Hk] as %key %err ⟨Hk, Hkey⟩
  cases hP : parseXOnly (toU8 pubKey) with
  | none =>
    simp only [parsedXKey, hP]
    icases Hkey with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok i =>
      try wp_auto
      rw [verify_false_of_parse_none hP, Bool.and_false]
      iapply HΦ
      iframe
  | some P =>
    simp only [parsedXKey, hP]
    icases Hkey with ⟨%Herr, %k, Hkey, %hk⟩
    subst Herr
    try wp_auto
    wp_apply (wpSchnorrSignatureParseLeaf A B ev ssig sig dq) $$ [$Hs] as %e1 ⟨Hs, %He1⟩
    · isplitl []
      · iexact Hgo
      · iexact Hev
    by_cases hsp : schnorrSigParses (toU8 sig) = true
    swap
    · cases e1 with
      | nil => exact absurd (He1.1 rfl) hsp
      | ok i =>
        try wp_auto
        rw [verify_false_of_sig hsp, Bool.and_false]
        iapply HΦ
        iframe
    obtain rfl : e1 = interface.nil := He1.2 hsp
    try wp_auto
    wp_apply (wpSchnorrParseSignature A B ssig sig dq) $$ [$Hs] as %sp %err2 ⟨Hs, Hsig⟩
    have hpar : (toU8 sig).length = 64 ∧ natOfBytes ((toU8 sig).take 32) < fieldPrime := by
      simp only [schnorrSigParses, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
      exact ⟨hsp.1.1, hsp.1.2⟩
    rw [parsedSchnorrSig, if_pos hpar]
    icases Hsig with ⟨%Herr2, %sv, Hsv, %hsv⟩
    subst Herr2
    try wp_auto
    have hlift : liftX (natOfBytes (toU8 pubKey)) = some P := by
      have hl : (toU8 pubKey).length = 32 := by
        by_contra h; rw [parseXOnly_eq_none_of_length_ne h] at hP; cases hP
      simpa [parseXOnly, hl] using hP
    obtain ⟨y, rfl⟩ := liftX_affine hlift
    wp_apply (wpSchnorrSigVerify A B G CF F Hp Ht sp sv shash stag hash key k _ y (DFrac.own 1) dq
      (DFrac.own 1) hsv.1 hsv.2.2.1 hk hlift) $$ [Hsv Hh Hkey] as ⟨Hsv, Hh, Hkey⟩
    · iframe
      try (isplitl [] <;> first | iexact Hg | iexact Htag)
    rw [← length_toU8 hash, verify_eq_core hP hsp, ← hsv.2.1, ← hsv.2.2.2]
    iapply HΦ
    iframe

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

/-- `SecpEcdsaHyps` and `SecpSchnorrHyps` give the x-only key parse leaf. -/
theorem schnorrPubKeyParseContract_of (E : SecpEcdsaHyps GF) (S : SecpSchnorrHyps GF) :
    SchnorrPubKeyParseContract GF := by
  have := E.fieldVal
  have := E.modNScalar
  have := E.jacobianPoint
  have := E.publicKey
  have := E.btcecParsePubKey_unfold
  have := S.schnorrPubKeyParse_unfold
  have := S.xParsePubKey_unfold
  exact wpSchnorrPubKeyParse E.parsePubKey S.arith.errorf

/-- `SecpEcdsaHyps` and `SecpSchnorrHyps` give the signature parse leaf. -/
theorem schnorrSignatureParseContract_of (E : SecpEcdsaHyps GF) (S : SecpSchnorrHyps GF) :
    SchnorrSignatureParseContract GF := by
  have := E.fieldVal
  have := E.modNScalar
  have := E.jacobianPoint
  have := E.publicKey
  have := S.signature
  have := S.error
  have := S.errorKind
  have := S.schnorrSignatureParse_unfold
  have := S.scalarBelowOrder_unfold
  have := S.parseSignature_unfold
  have := S.newSignature_unfold
  have := S.signatureError_unfold
  obtain ⟨ev, Hev⟩ := S.errSTooBig
  intro s sig dq
  wp_start_folded as Hs
  ihave #Hgo := S.groupOrder
  ihave #Hev := Hev
  wp_apply (wpSchnorrSignatureParseLeaf E.arith S.arith ev s sig dq) $$ [$Hs $Hgo $Hev]
    as %err ⟨Hs, %Herr⟩
  iapply HΦ
  iframe
  ipureintro
  exact Herr

/-- `SecpEcdsaHyps`, `SecpSchnorrHyps` and the tagged-hash contract give the
BIP340 verification leaf. -/
theorem schnorrVerifyContract_of (E : SecpEcdsaHyps GF) (S : SecpSchnorrHyps GF)
    (Ht : ChainhashTaggedHashContract GF) : SchnorrVerifyContract GF := by
  have := E.fieldVal
  have := E.modNScalar
  have := E.jacobianPoint
  have := E.publicKey
  have := E.signature
  have := E.btcecParsePubKey_unfold
  have := S.signature
  have := S.error
  have := S.errorKind
  have := S.hash
  have := S.schnorrVerify_unfold
  have := S.schnorrSignatureParse_unfold
  have := S.scalarBelowOrder_unfold
  have := S.xParsePubKey_unfold
  have := S.parseSignature_unfold
  have := S.newSignature_unfold
  have := S.signatureError_unfold
  have := S.serializePubKey_unfold
  have := S.schnorrVerifyInner_unfold
  have := S.scalarBaseMult_unfold
  have := S.scalarMult_unfold
  have := S.addNonConst_unfold
  have := S.isOnCurve_unfold
  obtain ⟨ev, Hev⟩ := S.errSTooBig
  obtain ⟨stag, Htg⟩ := S.challengeTag
  intro spk ssig shash pubKey sig hash dq
  wp_start_folded as ⟨Hk, Hs, Hh⟩
  ihave #Hgo := S.groupOrder
  ihave #Hev := Hev
  ihave ⟨#Hg, #Htag⟩ := Htg
  wp_apply (wpSchnorrVerifyLeaf E.arith S.arith E.group E.curve S.facts E.parsePubKey Ht ev stag
    spk ssig shash pubKey sig hash dq) $$ [$Hk $Hs $Hh $Hgo $Hev $Hg $Htag] as ⟨Hk, Hs, Hh⟩
  iapply HΦ
  iframe

end
end TxscriptSecp

namespace TxscriptCrypto

open Iris

/-- `scriptcrypto.SchnorrPubKeyParse` meets its contract, proved from the
`SecpEcdsaHyps` and `SecpSchnorrHyps` fields. -/
theorem ScriptCryptoContracts.schnorrPubKeyParse [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (C : ScriptCryptoContracts GF) : SchnorrPubKeyParseContract GF :=
  TxscriptSecp.schnorrPubKeyParseContract_of C.secpEcdsa C.secpSchnorr

/-- `scriptcrypto.SchnorrSignatureParse` meets its contract, proved from the
`SecpEcdsaHyps` and `SecpSchnorrHyps` fields. -/
theorem ScriptCryptoContracts.schnorrSignatureParse [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (C : ScriptCryptoContracts GF) : SchnorrSignatureParseContract GF :=
  TxscriptSecp.schnorrSignatureParseContract_of C.secpEcdsa C.secpSchnorr

/-- `scriptcrypto.SchnorrVerify` meets its contract, proved from the
`SecpEcdsaHyps` and `SecpSchnorrHyps` fields and the tagged-hash contract. -/
theorem ScriptCryptoContracts.schnorrVerify [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (C : ScriptCryptoContracts GF) : SchnorrVerifyContract GF :=
  TxscriptSecp.schnorrVerifyContract_of C.secpEcdsa C.secpSchnorr C.chainhashTaggedHash

end TxscriptCrypto
end Perennial
