import Txscript.Crypto.Secp.ScalarInverse
import Txscript.Crypto.Secp.EcdsaFacts
import Txscript.Crypto.Secp.Init

/-!
  # dcrd's ECDSA verifier against `Ecdsa.verify`

  The protocol layer of the ECDSA leaf. secp256k1/v4's `Signature.Verify`
  (`ecdsa/signature.go`) is proved to return the Lean rule's `Ecdsa.verify`
  on the point its public key represents, from the field, scalar and group
  contracts of `Arith.lean`, `CurveFacts` and the translated
  `makeOrderAsFieldVal` (`wpMakeOrderAsFieldVal`, which the dcrd fork calls
  where it adds `n` to `r`); with it the wrappers it is reached through.

  The proof follows the body: the zero checks on `r` and `s`; `e` from the
  hash reduced modulo `n`; `w = s⁻¹`, `u₁ = e·w`, `u₂ = r·w`; `R = u₁G + u₂Q`
  through `ScalarBaseMultNonConst`, `ScalarMultNonConst` and `AddNonConst`;
  Go's infinity test on `R`'s Jacobian coordinates; then the comparison of
  `r·Z²` and, if `r < p - n`, of `(r + n)·Z²` with `X`, which
  `EcdsaFacts.ofR_eq_check` identifies with `x(R) mod n = r`.

  Checked claims:
  * `wpModNScalarToField`, `wpAsJacobian`, `wpNewSignature`,
    `wpBtcecNewSignature`, `wpBtcecParsePubKey`: the helpers, from their
    bodies and the contracts.
  * `wpVerify`: `Signature.Verify` returns `Ecdsa.verify P z r s` for a key
    representing `P` on the curve.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open _root_.BtcLean.Btcd.Secp
open github_com.decred.dcrd.dcrec
open TxscriptCrypto _root_.BtcLean.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
variable [secp256k1.v4.ecdsa.Signature.TypeAssumptions]

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [secp256k1.v4.ecdsa.Signature.TypeAssumptions] in
/-- The field points-to of a signature give back the signature's. -/
theorem sig_combine (sig : Loc) (sv : secp256k1.v4.ecdsa.Signature) (dq : DFrac)
    (h : sig ≠ null) :
    (structFieldRef secp256k1.v4.ecdsa.Signature go!"r" sig ↦{dq} sv.r' ∗
      structFieldRef secp256k1.v4.ecdsa.Signature go!"s" sig ↦{dq} sv.s' : IProp GF) ⊢
      sig ↦{dq} sv := by
  iintro ⟨Hr, Hs⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [secp256k1.v4.ecdsa.Signature.TypeAssumptions] in
/-- The field points-to of a Jacobian point give back the point's. -/
theorem jac_combine (p : Loc) (J : secp256k1.v4.JacobianPoint) (h : p ≠ null) :
    (structFieldRef secp256k1.v4.JacobianPoint go!"X" p ↦ J.X' ∗
      structFieldRef secp256k1.v4.JacobianPoint go!"Y" p ↦ J.Y' ∗
      structFieldRef secp256k1.v4.JacobianPoint go!"Z" p ↦ J.Z' : IProp GF) ⊢ p ↦ J := by
  iintro ⟨HX, HY, HZ⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [secp256k1.v4.ecdsa.Signature.TypeAssumptions] in
/-- The field points-to of a public key give back the key's. -/
theorem pk_combine (p : Loc) (k : secp256k1.v4.PublicKey) (dq : DFrac) (h : p ≠ null) :
    (structFieldRef secp256k1.v4.PublicKey go!"x" p ↦{dq} k.x' ∗
      structFieldRef secp256k1.v4.PublicKey go!"y" p ↦{dq} k.y' : IProp GF) ⊢ p ↦{dq} k := by
  iintro ⟨Hx, Hy⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe

omit [secp256k1.v4.ecdsa.Signature.TypeAssumptions] in
/-- `modNScalarToField(v)` returns the field value of the scalar `v < n < p`,
normalized. -/
theorem wpModNScalarToField (A : SecpArith GF)
    [FuncUnfold secp256k1.v4.ecdsa.modNScalarToField [] secp256k1.v4.ecdsa.modNScalarToField.impl]
    (s : Loc) (v : secp256k1.v4.ModNScalar) (dq : DFrac) (hv : MsValid v) :
    {{ (s ↦{dq} v : IProp GF) }}
      (App (Val #(functions secp256k1.v4.ecdsa.modNScalarToField [])) (Val #s))
    {{ (w : secp256k1.v4.FieldVal), RET #w; s ↦{dq} v ∗
        ⌜FvNorm w ∧ fvNat w = msNat v⌝ }} := by
  wp_start as Hs
  try wp_auto
  wp_apply (A.scalarPutBytes s buf_ptr v _ dq hv) $$ [$Hs $buf] as ⟨Hs, buf⟩
  have hlt : msNat v < 256 ^ 32 := lt_trans hv.2 (by decide)
  have hval : natOfBytes (toU8 (ofU8 (bytesOfNat 32 (msNat v)))) = msNat v := by
    rw [toU8_ofU8, natOfBytes_bytesOfNat hlt]
  have hlen : (ofU8 (bytesOfNat 32 (msNat v))).length = 32 := by simp
  generalize ofU8 (bytesOfNat 32 (msNat v)) = bs at hval hlen
  wp_apply (A.fieldSetBytes _ buf_ptr _ (array.mk 32 bs) (DFrac.own 1) hlen) $$ [$fv $buf]
    as %w ⟨fv, buf, %Hw⟩
  have hp : msNat v < fieldPrime := lt_trans hv.2 groupOrder_lt_fieldPrime
  obtain ⟨hw1, hw2⟩ := Hw (by simp only; rw [hval]; exact hp)
  iapply HΦ
  iframe
  ipureintro
  exact ⟨hw1, by rw [hw2]; exact hval⟩

/-- `p.AsJacobian(result)` stores `(x, y, 1)` for the key's coordinates. -/
theorem wpAsJacobian (A : SecpArith GF) (p r : Loc) (k : secp256k1.v4.PublicKey)
    (J0 : secp256k1.v4.JacobianPoint) (dq : DFrac) :
    {{ (p ↦{dq} k ∗ r ↦ J0 : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.PublicKey.ty) go!"AsJacobian" #p))
        (Val #r))
    {{ RET #(); p ↦{dq} k ∗ ∃ z : secp256k1.v4.FieldVal,
        r ↦ secp256k1.v4.JacobianPoint.mk k.x' k.y' z ∗ ⌜FvNorm z ∧ fvNat z = 1⌝ }} := by
  wp_start as ⟨Hp, Hr⟩
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ Hp
  ihave %Hrn := typedPointsto_not_null _ _ _ $$ Hr
  iStructNamed Hp
  iStructNamed Hr
  try wp_auto
  wp_apply (wpFieldSet _ _ J0.X' k.x' dq) $$ [$X $x] as ⟨X, x⟩
  wp_apply (wpFieldSet _ _ J0.Y' k.y' dq) $$ [$Y $y] as ⟨Y, y⟩
  wp_apply (A.fieldSetInt _ J0.Z' (W16 1)) $$ [$Z] as %z ⟨Z, %Hz⟩
  iapply HΦ
  isplitl [x y]
  · iapply pk_combine _ _ _ Hpn
    iframe
  · iexists z
    isplitl [X Y Z]
    · iapply jac_combine _ _ Hrn
      iframe
    · ipureintro; exact Hz

-- The proof symbolically executes the whole verifier, about thirty calls, in one goal.
set_option maxHeartbeats 1000000 in
/-- dcrd's `Signature.Verify` (secp256k1/v4/ecdsa), on a signature `(r, s)` of
scalars and a public key representing a point `P` on the curve, returns
`Ecdsa.verify P z r s` with `z` the first (at most) 32 bytes of the hash, read
big-endian; given the field, scalar and group contracts, `CurveFacts`, and the
translated `makeOrderAsFieldVal`, which returns `n`. -/
theorem wpVerify (A : SecpArith GF) (G : SecpGroup GF) (F : CurveFacts)
    [FuncUnfold secp256k1.v4.ecdsa.modNScalarToField [] secp256k1.v4.ecdsa.modNScalarToField.impl]
    [FuncUnfold secp256k1.v4.inverseFermat [] secp256k1.v4.inverseFermat.impl]
    [FuncUnfold secp256k1.v4.ecdsa.makeOrderAsFieldVal []
      secp256k1.v4.ecdsa.makeOrderAsFieldVal.impl]
    (sig pk : Loc) (sv : secp256k1.v4.ecdsa.Signature) (k : secp256k1.v4.PublicKey) (P : Point)
    (sh : GoSlice) (hash : List w8) (dq dqk dqh : DFrac)
    (hr : MsValid sv.r') (hs : MsValid sv.s') (hk : PubKeyRep k P) (hP : P.OnCurve) :
    {{ (sig ↦{dq} sv ∗ pk ↦{dqk} k ∗ sh ↦*{dqh} hash : IProp GF) }}
      (App (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ecdsa.Signature.ty)
        go!"Verify" #sig)) (Val #sh)) (Val #pk))
    {{ RET #(Ecdsa.verify P (natOfBytes (toU8 (hash.take 32))) (msNat sv.r') (msNat sv.s'));
        sig ↦{dq} sv ∗ pk ↦{dqk} k ∗ sh ↦*{dqh} hash }} := by
  generalize hb : Ecdsa.verify P (natOfBytes (toU8 (hash.take 32))) (msNat sv.r')
    (msNat sv.s') = b
  wp_start as ⟨Hsig, Hpk, Hh⟩
  ihave %Hsn := typedPointsto_not_null _ _ _ $$ Hsig
  iStructNamed Hsig
  try wp_auto
  wp_apply (A.scalarIsZero _ sv.r' dq hr) $$ [$r] as r
  by_cases hr0 : msNat sv.r' = 0
  · rw [hr0, Ecdsa.verify_eq_false_of_r_eq_zero] at hb
    subst hb
    simp only [hr0, _root_.decide_true]
    try wp_auto
    iapply HΦ
    isplitl [r s]
    · iapply sig_combine _ _ _ Hsn
      iframe
    · iframe
  simp only [hr0, _root_.decide_false]
  try wp_auto
  wp_apply (A.scalarIsZero _ sv.s' dq hs) $$ [$s] as s
  by_cases hs0 : msNat sv.s' = 0
  · rw [hs0, Ecdsa.verify_eq_false_of_s_eq_zero] at hb
    subst hb
    simp only [hs0, _root_.decide_true]
    try wp_auto
    iapply HΦ
    isplitl [r s]
    · iapply sig_combine _ _ _ Hsn
      iframe
    · iframe
  simp only [hs0, _root_.decide_false]
  try wp_auto
  wp_apply (A.scalarSetByteSlice _ sh _ hash dqh) $$ [$e $Hh] as %ev ⟨e, Hh, %Hev⟩
  wp_alloc nw as Hw
  try wp_auto
  wp_apply (wpInverseValNonConst A A.inverseCandidate nw _ _ sv.s' dq hs) $$ [$Hw $s]
    as %wv ⟨Hw, s, %Hwv⟩
  wp_alloc nu1 as Hu1
  try wp_auto
  wp_apply (A.scalarMul2 nu1 _ nw _ ev wv (DFrac.own 1) (DFrac.own 1) Hev.1 Hwv.1)
    $$ [$Hu1 $e $Hw] as %u1v ⟨Hu1, e, Hw, %Hu1v⟩
  wp_alloc nu2 as Hu2
  try wp_auto
  wp_apply (A.scalarMul2 nu2 _ nw _ sv.r' wv dq (DFrac.own 1) hr Hwv.1)
    $$ [$Hu2 $r $Hw] as %u2v ⟨Hu2, r, Hw, %Hu2v⟩
  wp_apply (wpAsJacobian A pk _ k _ dqk) $$ [$Hpk $Q] as ⟨Hpk, %zQ, Q, %HzQ⟩
  have hJQ := jacRep_of_pubKey hk HzQ.1 HzQ.2
  obtain ⟨-, -, hPxy⟩ := hk
  rw [hPxy] at hJQ hP
  wp_apply (G.scalarBaseMult nu1 _ u1v _ (DFrac.own 1) Hu1v.1) $$ [$Hu1 $u1G]
    as %J1 ⟨Hu1, u1G, %HJ1⟩
  wp_apply (G.scalarMult nu2 _ _ u2v _ _ _ _ (DFrac.own 1) (DFrac.own 1) Hu2v.1 hJQ hP)
    $$ [$Hu2 $Q $u2Q] as %J2 ⟨Hu2, Q, u2Q, %HJ2⟩
  have hon1 := smul_onCurve F Point.generator_onCurve (msNat u1v)
  have hon2 := smul_onCurve F hP (msNat u2v)
  wp_apply (G.addNonConst _ _ _ J1 J2 _ _ _ (DFrac.own 1) (DFrac.own 1) HJ1 HJ2 hon1 hon2)
    $$ [$u1G $u2Q $X] as %J ⟨u1G, u2Q, X, %HJ⟩
  have hRon := F.add_onCurve hon1 hon2
  have hRspec : Ecdsa.verify P (natOfBytes (toU8 (hash.take 32))) (msNat sv.r') (msNat sv.s') =
      ofR (Point.add (Point.smul (msNat u1v) Point.generator)
        (Point.smul (msNat u2v) (.affine (fvNat k.x') (fvNat k.y')))) (msNat sv.r') := by
    rw [verify_eq_ofR _ _ _ _ hr0 hs0 hr.2 hs.2, Hu1v.2, Hu2v.2, Hev.2, Hwv.2, hPxy]
  have HJn := jacRep_norm HJ
  ihave %HXn := typedPointsto_not_null _ _ _ $$ X
  iStructNamedPrefix X "X"
  try wp_auto
  wp_apply (A.fieldIsZero _ J.X' (DFrac.own 1) HJn.1) $$ [$XX] as XX
  by_cases hx0 : fvNat J.X' = 0
  · simp only [hx0, _root_.decide_true]
    try wp_auto
    wp_apply (A.fieldIsZero _ J.Y' (DFrac.own 1) HJn.2.1) $$ [$XY] as XY
    by_cases hy0 : fvNat J.Y' = 0
    · rw [hRspec, ofR_eq_false_of_test HJ hRon hr0 (Or.inl ⟨hx0, hy0⟩)] at hb
      subst hb
      simp only [hy0, _root_.decide_true]
      try wp_auto
      iapply HΦ
      isplitl [r s]
      · iapply sig_combine _ _ _ Hsn
        iframe
      · iframe
    · simp only [hy0, _root_.decide_false]
      try wp_auto
      wp_apply (A.fieldIsZero _ J.Z' (DFrac.own 1) HJn.2.2) $$ [$XZ] as XZ
      by_cases hz0 : fvNat J.Z' = 0
      · rw [hRspec, ofR_eq_false_of_test HJ hRon hr0 (Or.inr hz0)] at hb
        subst hb
        simp only [hz0, _root_.decide_true]
        try wp_auto
        iapply HΦ
        isplitl [r s]
        · iapply sig_combine _ _ _ Hsn
          iframe
        · iframe
      · have ht : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) := by tauto
        simp only [hz0, _root_.decide_false]
        try wp_auto
        obtain ⟨x, y, hRxy, hx, hZu, hXe⟩ := affine_of_not_test HJ hRon ht
        wp_alloc nz as Hz
        try wp_auto
        wp_apply (A.fieldSquareVal nz _ _ J.Z' (DFrac.own 1)
          (fvMag_mono (by norm_num) (fvNorm_mag HJn.2.2))) $$ [$Hz $XZ] as %zv ⟨Hz, XZ, %Hzv⟩
        wp_apply (wpModNScalarToField A _ sv.r' dq hr) $$ [$r] as %rf ⟨r, %Hrf⟩
        wp_alloc nres as Hres
        try wp_auto
        wp_apply (A.fieldMul2 nres sigRModP_ptr nz _ rf zv (DFrac.own 1) (DFrac.own 1)
          (fvMag_mono (by norm_num) (fvNorm_mag Hrf.1)) (fvMag_mono (by norm_num) Hzv.1))
          $$ [$Hres $sigRModP $Hz] as %m1 ⟨Hres, sigRModP, Hz, %Hm1⟩
        wp_apply (A.fieldNormalize nres m1 (fvMag_mono (by norm_num) Hm1.1)) $$ [$Hres]
          as %res1 ⟨Hres, %Hres1⟩
        try wp_auto
        wp_apply (A.fieldEquals nres _ res1 J.X' (DFrac.own 1) (DFrac.own 1) Hres1.1 HJn.1)
          $$ [$Hres $XX] as ⟨Hres, XX⟩
        have key := ofR_eq_check (y := y) (r := msNat sv.r') (zsq := fvNat zv) hx hr.2 HJn.1.2
          hZu hXe
          (by rw [Hzv.2])
        rw [← hRxy, ← hRspec, hb] at key
        have e1 : msNat sv.r' * fvNat zv % fieldPrime = fvNat res1 := by
          rw [Hres1.2, Hm1.2, Hrf.2]
        rw [e1] at key
        by_cases hc1 : fvNat res1 = fvNat J.X'
        · simp only [hc1, _root_.decide_true, Bool.true_or] at key
          subst key
          simp only [hc1, _root_.decide_true]
          try wp_auto
          iapply HΦ
          isplitl [r s]
          · iapply sig_combine _ _ _ Hsn
            iframe
          · iframe
        · simp only [hc1, _root_.decide_false, Bool.false_or] at key
          simp only [hc1, _root_.decide_false]
          try wp_auto
          wp_apply (A.fieldIsGtOrEqPrimeMinusOrder sigRModP_ptr rf (DFrac.own 1) Hrf.1)
            $$ [$sigRModP] as sigRModP
          rw [Hrf.2]
          by_cases hc2 : fieldPrime - groupOrder ≤ msNat sv.r'
          · simp only [hc2, _root_.decide_true, Bool.not_true, Bool.false_and] at key
            subst key
            simp only [hc2, _root_.decide_true]
            try wp_auto
            iapply HΦ
            isplitl [r s]
            · iapply sig_combine _ _ _ Hsn
              iframe
            · iframe
          · simp only [hc2, _root_.decide_false, Bool.not_false, Bool.true_and] at key
            simp only [hc2, _root_.decide_false]
            try wp_auto
            wp_apply (wpMakeOrderAsFieldVal A) as %ord %Hordv
            obtain ⟨hord, hordv⟩ := Hordv
            try wp_auto
            wp_apply (A.fieldAdd sigRModP_ptr _ rf ord (DFrac.own 1) 1 1 (fvNorm_mag Hrf.1)
              (fvNorm_mag hord) (by norm_num)) $$ [$sigRModP $orderAsFieldVal]
              as %rs ⟨sigRModP, -, %Hrs⟩
            try wp_auto
            wp_apply (A.fieldMul2 nres sigRModP_ptr nz _ rs zv (DFrac.own 1) (DFrac.own 1)
              (fvMag_mono (by norm_num) Hrs.1) (fvMag_mono (by norm_num) Hzv.1))
              $$ [$Hres $sigRModP $Hz] as %m2 ⟨Hres, sigRModP, Hz, %Hm2⟩
            wp_apply (A.fieldNormalize nres m2 (fvMag_mono (by norm_num) Hm2.1)) $$ [$Hres]
              as %res2 ⟨Hres, %Hres2⟩
            try wp_auto
            wp_apply (A.fieldEquals nres _ res2 J.X' (DFrac.own 1) (DFrac.own 1) Hres2.1 HJn.1)
              $$ [$Hres $XX] as ⟨Hres, XX⟩
            have e3 : (msNat sv.r' + groupOrder) * fvNat zv % fieldPrime = fvNat res2 := by
              rw [Hres2.2, Hm2.2, Hrs.2, Hrf.2, hordv]
            rw [e3] at key
            subst key
            try wp_auto
            iapply HΦ
            isplitl [r s]
            · iapply sig_combine _ _ _ Hsn
              iframe
            · iframe
  · simp only [hx0, _root_.decide_false]
    try wp_auto
    wp_apply (A.fieldIsZero _ J.Z' (DFrac.own 1) HJn.2.2) $$ [$XZ] as XZ
    by_cases hz0 : fvNat J.Z' = 0
    · rw [hRspec, ofR_eq_false_of_test HJ hRon hr0 (Or.inr hz0)] at hb
      subst hb
      simp only [hz0, _root_.decide_true]
      try wp_auto
      iapply HΦ
      isplitl [r s]
      · iapply sig_combine _ _ _ Hsn
        iframe
      · iframe
    · have ht : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) := by tauto
      simp only [hz0, _root_.decide_false]
      try wp_auto
      obtain ⟨x, y, hRxy, hx, hZu, hXe⟩ := affine_of_not_test HJ hRon ht
      wp_alloc nz as Hz
      try wp_auto
      wp_apply (A.fieldSquareVal nz _ _ J.Z' (DFrac.own 1)
        (fvMag_mono (by norm_num) (fvNorm_mag HJn.2.2))) $$ [$Hz $XZ] as %zv ⟨Hz, XZ, %Hzv⟩
      wp_apply (wpModNScalarToField A _ sv.r' dq hr) $$ [$r] as %rf ⟨r, %Hrf⟩
      wp_alloc nres as Hres
      try wp_auto
      wp_apply (A.fieldMul2 nres sigRModP_ptr nz _ rf zv (DFrac.own 1) (DFrac.own 1)
        (fvMag_mono (by norm_num) (fvNorm_mag Hrf.1)) (fvMag_mono (by norm_num) Hzv.1))
        $$ [$Hres $sigRModP $Hz] as %m1 ⟨Hres, sigRModP, Hz, %Hm1⟩
      wp_apply (A.fieldNormalize nres m1 (fvMag_mono (by norm_num) Hm1.1)) $$ [$Hres]
        as %res1 ⟨Hres, %Hres1⟩
      try wp_auto
      wp_apply (A.fieldEquals nres _ res1 J.X' (DFrac.own 1) (DFrac.own 1) Hres1.1 HJn.1)
        $$ [$Hres $XX] as ⟨Hres, XX⟩
      have key := ofR_eq_check (y := y) (r := msNat sv.r') (zsq := fvNat zv) hx hr.2 HJn.1.2
          hZu hXe
        (by rw [Hzv.2])
      rw [← hRxy, ← hRspec, hb] at key
      have e1 : msNat sv.r' * fvNat zv % fieldPrime = fvNat res1 := by
        rw [Hres1.2, Hm1.2, Hrf.2]
      rw [e1] at key
      by_cases hc1 : fvNat res1 = fvNat J.X'
      · simp only [hc1, _root_.decide_true, Bool.true_or] at key
        subst key
        simp only [hc1, _root_.decide_true]
        try wp_auto
        iapply HΦ
        isplitl [r s]
        · iapply sig_combine _ _ _ Hsn
          iframe
        · iframe
      · simp only [hc1, _root_.decide_false, Bool.false_or] at key
        simp only [hc1, _root_.decide_false]
        try wp_auto
        wp_apply (A.fieldIsGtOrEqPrimeMinusOrder sigRModP_ptr rf (DFrac.own 1) Hrf.1)
          $$ [$sigRModP] as sigRModP
        rw [Hrf.2]
        by_cases hc2 : fieldPrime - groupOrder ≤ msNat sv.r'
        · simp only [hc2, _root_.decide_true, Bool.not_true, Bool.false_and] at key
          subst key
          simp only [hc2, _root_.decide_true]
          try wp_auto
          iapply HΦ
          isplitl [r s]
          · iapply sig_combine _ _ _ Hsn
            iframe
          · iframe
        · simp only [hc2, _root_.decide_false, Bool.not_false, Bool.true_and] at key
          simp only [hc2, _root_.decide_false]
          try wp_auto
          wp_apply (wpMakeOrderAsFieldVal A) as %ord %Hordv
          obtain ⟨hord, hordv⟩ := Hordv
          try wp_auto
          wp_apply (A.fieldAdd sigRModP_ptr _ rf ord (DFrac.own 1) 1 1 (fvNorm_mag Hrf.1)
            (fvNorm_mag hord) (by norm_num)) $$ [$sigRModP $orderAsFieldVal]
            as %rs ⟨sigRModP, -, %Hrs⟩
          try wp_auto
          wp_apply (A.fieldMul2 nres sigRModP_ptr nz _ rs zv (DFrac.own 1) (DFrac.own 1)
            (fvMag_mono (by norm_num) Hrs.1) (fvMag_mono (by norm_num) Hzv.1))
            $$ [$Hres $sigRModP $Hz] as %m2 ⟨Hres, sigRModP, Hz, %Hm2⟩
          wp_apply (A.fieldNormalize nres m2 (fvMag_mono (by norm_num) Hm2.1)) $$ [$Hres]
            as %res2 ⟨Hres, %Hres2⟩
          try wp_auto
          wp_apply (A.fieldEquals nres _ res2 J.X' (DFrac.own 1) (DFrac.own 1) Hres2.1 HJn.1)
            $$ [$Hres $XX] as ⟨Hres, XX⟩
          have e3 : (msNat sv.r' + groupOrder) * fvNat zv % fieldPrime = fvNat res2 := by
            rw [Hres2.2, Hm2.2, Hrs.2, Hrf.2, hordv]
          rw [e3] at key
          subst key
          try wp_auto
          iapply HΦ
          isplitl [r s]
          · iapply sig_combine _ _ _ Hsn
            iframe
          · iframe

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- secp256k1/v4 `ecdsa.NewSignature(r, s)` returns a fresh signature holding
copies of `*r` and `*s`. -/
theorem wpNewSignature
    [FuncUnfold secp256k1.v4.ecdsa.NewSignature [] secp256k1.v4.ecdsa.NewSignature.impl]
    (r s : Loc) (vr vs : secp256k1.v4.ModNScalar) (dqr dqs : DFrac) :
    {{ (r ↦{dqr} vr ∗ s ↦{dqs} vs : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.ecdsa.NewSignature [])) (Val #r)) (Val #s))
    {{ (sig : Loc), RET #sig; r ↦{dqr} vr ∗ s ↦{dqs} vs ∗
        sig ↦ secp256k1.v4.ecdsa.Signature.mk vr vs }} := by
  wp_start as ⟨Hr, Hs⟩
  try wp_auto
  iapply HΦ
  iframe

/-- btcec/v2 `ecdsa.NewSignature` is secp256k1/v4's. -/
theorem wpBtcecNewSignature
    [FuncUnfold secp256k1.v4.ecdsa.NewSignature [] secp256k1.v4.ecdsa.NewSignature.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature.impl]
    (r s : Loc) (vr vs : secp256k1.v4.ModNScalar) (dqr dqs : DFrac) :
    {{ (r ↦{dqr} vr ∗ s ↦{dqs} vs : IProp GF) }}
      (App (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature [])) (Val #r))
        (Val #s))
    {{ (sig : Loc), RET #sig; r ↦{dqr} vr ∗ s ↦{dqs} vs ∗
        sig ↦ secp256k1.v4.ecdsa.Signature.mk vr vs }} := by
  wp_start as ⟨Hr, Hs⟩
  try wp_auto
  wp_apply (wpNewSignature r s vr vs dqr dqs) $$ [$Hr $Hs] as %sig ⟨Hr, Hs, Hsig⟩
  try wp_auto
  iapply HΦ
  iframe

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [secp256k1.v4.ecdsa.Signature.TypeAssumptions] in
/-- btcec/v2 `ParsePubKey` is secp256k1/v4's. -/
theorem wpBtcecParsePubKey (Hp : ParsePubKeyContract GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    (s : GoSlice) (bs : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.ParsePubKey [])) (Val #s))
    {{ (key : Loc) (err : GoInterface), RET (PairV #key #err); s ↦*{dq} bs ∗
        parsedKey GF key err (toU8 bs) }} := by
  wp_start as Hs
  try wp_auto
  wp_apply (Hp s bs dq) $$ [$Hs] as %key %err ⟨Hs, Hk⟩
  try wp_auto
  iapply HΦ
  iframe


end
end TxscriptSecp
end Perennial
