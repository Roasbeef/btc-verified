import Txscript.Crypto.Hashes
import Txscript.Crypto.LaxDer
import Txscript.Crypto.Secp.Copy
import Txscript.Crypto.Secp.Schnorr
import Txscript.Crypto.Secp.TaprootHyps

/-!
  # The taproot output-key leaves from btcec and secp256k1/v4

  `scriptcrypto.taprootOutputKeyFromTweak` and `scriptcrypto.TaprootOutputKey`
  are proved here from their bodies, the x-only key parser
  (`wpSchnorrParsePubKey`), the range check `ScalarBelowOrder`
  (`wpScalarBelowOrder`), the TapTweak hash (`wpTapTweakHash`), the group
  contracts, `ToAffine`, the two serialisations of `Schnorr.lean`, and
  btcec's `NewPublicKey` (`wpBtcecNewPublicKey`, `Copy.lean`).

  `taprootOutputKeyFromTweak` checks the tweak against `n` first, then parses
  the key, forms `Q = P + t⋅G` with `ScalarBaseMultNonConst` and
  `AddNonConst`, and makes Go's infinity test `(X = 0 ∧ Y = 0) ∨ Z = 0` on the
  Jacobian result. On a point of the curve that test holds exactly at the
  point at infinity (`eq_infinity_of_test`, since `(0, 0)` is not on the
  curve). Otherwise it converts `Q` to affine coordinates, copies the 32 bytes
  of `x` into the result and reads the parity from the compressed prefix.
  `TaprootOutputKey` parses the key, hashes it with the merkle root, and
  calls `taprootOutputKeyFromTweak`.

  Checked claims:
  * `eq_infinity_of_test`: Go's infinity test on a represented point of the
    curve holds only at the point at infinity.
  * `tweakOutcome_infinity`, `tweakOutcome_affine`: the two in-range outcomes
    of `TweakOutcome` the body returns.
  * `wpTaprootOutputKeyFromTweak`, `wpTaprootOutputKey`: the two leaves from
    their bodies.
  * `taprootOutputKeyFromTweakContract_of`, `taprootOutputKeyContract_of`:
    the contracts of `Contracts.lean` from `SecpEcdsaHyps`, `SecpSchnorrHyps`,
    `SecpTaprootHyps` and the tagged-hash contract.
-/

set_option linter.unusedSectionVars false

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open _root_.BtcLean.Btcd.Secp
open github_com.decred.dcrd.dcrec
open github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto _root_.BtcLean.Btcd.ScriptCrypto

/-- Go's infinity test `(X = 0 ∧ Y = 0) ∨ Z = 0` on a representation of a
point of the curve holds only when the point is the point at infinity. -/
theorem eq_infinity_of_test [GooseExts] {J : secp256k1.v4.JacobianPoint} {R : Point}
    (hJ : JacRep J R) (hR : R.OnCurve)
    (ht : (fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) : R = .infinity := by
  cases R with
  | infinity => rfl
  | affine x y =>
    obtain ⟨rfl, rfl⟩ := (jacRep_affine_isZero hJ hR.1 hR.2.1).mp ht
    exact absurd hR.2.2 (by decide)

/-- On 32 bytes, `scalarBelowOrder` is the comparison of their value with
`n`. -/
theorem scalarBelowOrder_eq_decide {b : List UInt8} (h : b.length = 32) :
    scalarBelowOrder b = decide (natOfBytes b < groupOrder) := by
  simp [scalarBelowOrder, h]

/-- The 32-byte zero array value Go allocates for `outputKey` is `zeroKey`. -/
theorem zeroVal_eq_zeroKey [GooseExts] : (zero_val (GoArray w8 32) : GoArray w8 32) = zeroKey :=
  rfl

/-- With a tweak below `n` and `P + t⋅G` the point at infinity, the zero key,
an even parity and the infinity error are the tweak outcome. -/
theorem tweakOutcome_infinity [GooseExts] {P : Point} {t : Nat}
    {tweakError infinityError : GoInterface} (ht : t < groupOrder)
    (hQ : Point.add P (Point.smul t Point.generator) = .infinity) :
    TweakOutcome P t tweakError infinityError (zero_val (GoArray w8 32)) false infinityError := by
  unfold TweakOutcome
  rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true hQ)]
  exact ⟨zeroVal_eq_zeroKey, rfl, rfl⟩

/-- With a tweak below `n` and `P + t⋅G` the affine point `(x, y)`, the 32
bytes of `x`, whether the compressed prefix of `y` is `0x03`, and the nil
error are the tweak outcome. -/
theorem tweakOutcome_affine [GooseExts] {P : Point} {t x y : Nat}
    {tweakError infinityError : GoInterface} (ht : t < groupOrder)
    (hQ : Point.add P (Point.smul t Point.generator) = .affine x y) :
    TweakOutcome P t tweakError infinityError (array.mk 32 (ofU8 (bytesOfNat 32 x)))
      (decide ((if y % 2 = 1 then W8 3 else W8 2) = W8 3)) interface.nil := by
  unfold TweakOutcome
  rw [ite_eq_left_of_eq_true _ _ (eq_true ht), hQ,
    ite_eq_right_of_eq_false _ _ (eq_false (by intro h; cases h))]
  refine ⟨rfl, ?_, rfl⟩
  simp only [outputKeyOfPoint]
  by_cases h : y % 2 = 1 <;> simp [h]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

set_option maxHeartbeats 4000000 in
-- The proof symbolically executes the whole body, about twenty calls, with
-- the two affine paths of Go's infinity test written out twice.
/-- With the package variables of the two tweak errors and of `groupOrder`,
`scriptcrypto.taprootOutputKeyFromTweak(internalKey, tweak)` returns zeros
and `ErrTapTweakOutOfRange` if `t = int(tweak) ≥ n`; else zeros and a non-nil
error if `parseXOnly` rejects the key; else, with `P` the lifted key, zeros
and `ErrTapTweakInfinity` if `P + t⋅G` is the point at infinity, and the 32
bytes of `x(P + t⋅G)`, the parity of `y` and nil otherwise. -/
theorem wpTaprootOutputKeyFromTweak (A : SecpArith GF) (B : SecpSchnorrArith GF)
    (G : SecpGroup GF) (CF : CurveFacts) (F : SchnorrFacts) (Hp : ParsePubKeyContract GF)
    [secp256k1.v4.ecdsa.Signature.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.NewPublicKey []
      github_com.btcsuite.btcd.btcec.v2.NewPublicKey.impl]
    [FuncUnfold secp256k1.v4.NewPublicKey [] secp256k1.v4.NewPublicKey.impl]
    [FuncUnfold scriptcrypto.taprootOutputKeyFromTweak []
      scriptcrypto.taprootOutputKeyFromTweak.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
      github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
    (sik : GoSlice) (internalKey : List w8) (tweak : GoArray w8 32) (dq : DFrac)
    (tweakError infinityError : GoInterface) (htl : tweak.arr.length = 32) :
    {{ (sik ↦*{dq} internalKey ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ tweakError ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ infinityError ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.taprootOutputKeyFromTweak [])) (Val #sik))
        (Val #tweak))
    {{ (key : GoArray w8 32) (odd : Bool) (err : GoInterface),
        RET (PairV (PairV #key #odd) #err);
        sik ↦*{dq} internalKey ∗
        ⌜match parseXOnly (toU8 internalKey) with
          | none =>
            key = zeroKey ∧ odd = false ∧
              (if natOfBytes (toU8 tweak.arr) < groupOrder then err ≠ interface.nil
              else err = tweakError)
          | some P =>
            TweakOutcome P (natOfBytes (toU8 tweak.arr)) tweakError infinityError key odd
              err⌝ }} := by
  wp_start as ⟨Hik, #Hte, #Hie, #Hgo⟩
  try wp_auto
  -- `ScalarBelowOrder(tapTweakHash[:])`, through a slice over the local array.
  rw [slice_arrayIndexRef_zero32]
  ihave Htw := slice_array (GF := GF) tapTweakHash_ptr 32 tweak (by rw [htl]; decide)
    $$ tapTweakHash
  wp_apply (wpScalarBelowOrder _ tweak.arr (DFrac.own 1)) $$ [$Htw $Hgo] as Htw
  ihave tapTweakHash := array_of_slice tapTweakHash_ptr tweak.arr $$ Htw
  rw [scalarBelowOrder_eq_decide (by rw [length_toU8]; exact htl)]
  by_cases ht : natOfBytes (toU8 tweak.arr) < groupOrder
  swap
  · -- The tweak is out of range.
    rw [decide_eq_false ht]
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    cases parseXOnly (toU8 internalKey) with
    | none => exact ⟨zeroVal_eq_zeroKey, rfl, by simp only [ht, ↓reduceIte]⟩
    | some P =>
      simp only [TweakOutcome, ht, ↓reduceIte, zeroVal_eq_zeroKey, and_self]
  rw [decide_eq_true ht]
  try wp_auto
  -- `key, err := schnorr.ParsePubKey(internalKey)`.
  wp_apply (wpSchnorrParsePubKey Hp B.errorf sik internalKey dq) $$ [$Hik] as %key %err ⟨Hik, Hkey⟩
  cases hP : parseXOnly (toU8 internalKey) with
  | none =>
    simp only [parsedXKey, hP]
    icases Hkey with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok i =>
      try wp_auto
      iapply HΦ
      iframe
      ipureintro
      exact ⟨zeroVal_eq_zeroKey, rfl, by simp only [ht, ↓reduceIte]; exact Herr⟩
  | some P =>
    simp only [parsedXKey, hP]
    icases Hkey with ⟨%Herr, %k, Hk, %hk⟩
    subst Herr
    have hl : (toU8 internalKey).length = 32 := by
      by_contra h; rw [parseXOnly_eq_none_of_length_ne h] at hP; cases hP
    have hlift : liftX (natOfBytes (toU8 internalKey)) = some P := by
      simpa [parseXOnly, hl] using hP
    have hPon := liftX_onCurve hlift
    try wp_auto
    -- `tweakScalar.SetBytes(&tapTweakHash)`: the tweak, which is below `n`.
    wp_apply (A.scalarSetBytes tweakScalar_ptr tapTweakHash_ptr _ (array.mk 32 tweak.arr)
      (DFrac.own 1) htl) $$ [$tweakScalar $tapTweakHash] as %vt ⟨tweakScalar, tapTweakHash, %Hvt⟩
    have hmt : msNat vt = natOfBytes (toU8 tweak.arr) := by
      rw [Hvt.2]; exact Nat.mod_eq_of_lt ht
    try wp_auto
    -- `key.AsJacobian(&internalPoint)`.
    wp_apply (wpAsJacobian A key internalPoint_ptr k _ (DFrac.own 1)) $$ [$Hk $internalPoint]
      as ⟨Hk, %z, internalPoint, %Hz⟩
    have hJP := jacRep_of_pubKey hk Hz.1 Hz.2
    try wp_auto
    -- `ScalarBaseMultNonConst(&tweakScalar, &tPoint)` and
    -- `AddNonConst(&internalPoint, &tPoint, &taprootKey)`.
    wp_apply (wpBtcecScalarBaseMult G tweakScalar_ptr tPoint_ptr vt _ (DFrac.own 1) Hvt.1)
      $$ [$tweakScalar $tPoint] as %J1 ⟨tweakScalar, tPoint, %HJ1⟩
    rw [hmt] at HJ1
    have hon1 := smul_onCurve CF Point.generator_onCurve (natOfBytes (toU8 tweak.arr))
    wp_apply (wpBtcecAddNonConst G internalPoint_ptr tPoint_ptr taprootKey_ptr _ J1 _ P _
      (DFrac.own 1) (DFrac.own 1) hJP HJ1 hPon hon1) $$ [$internalPoint $tPoint $taprootKey]
      as %J ⟨internalPoint, tPoint, taprootKey, %HJ⟩
    have hRon := CF.add_onCurve hPon hon1
    have HJn := jacRep_norm HJ
    ihave %HRn := typedPointsto_not_null _ _ _ $$ taprootKey
    iStructNamedPrefix taprootKey "K"
    try wp_auto
    -- Go's infinity test, `(X = 0 ∧ Y = 0) ∨ Z = 0`.
    wp_apply (A.fieldIsZero _ J.X' (DFrac.own 1) HJn.1) $$ [$KX] as KX
    by_cases hx0 : fvNat J.X' = 0
    · simp only [hx0, _root_.decide_true]
      try wp_auto
      wp_apply (A.fieldIsZero _ J.Y' (DFrac.own 1) HJn.2.1) $$ [$KY] as KY
      by_cases hy0 : fvNat J.Y' = 0
      · -- `X = 0` and `Y = 0`: the point at infinity.
        simp only [hy0, _root_.decide_true]
        try wp_auto
        have hQ := eq_infinity_of_test HJ hRon (Or.inl ⟨hx0, hy0⟩)
        iapply HΦ
        iframe
        ipureintro
        exact tweakOutcome_infinity ht hQ
      · simp only [hy0, _root_.decide_false]
        try wp_auto
        wp_apply (A.fieldIsZero _ J.Z' (DFrac.own 1) HJn.2.2) $$ [$KZ] as KZ
        by_cases hz0 : fvNat J.Z' = 0
        · -- `Z = 0`: the point at infinity.
          simp only [hz0, _root_.decide_true]
          try wp_auto
          have hQ := eq_infinity_of_test HJ hRon (Or.inr hz0)
          iapply HΦ
          iframe
          ipureintro
          exact tweakOutcome_infinity ht hQ
        · -- The test fails: `Q` is affine.
          simp only [hz0, _root_.decide_false]
          try wp_auto
          have htest : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) :=
            fun h => h.elim (fun h' => hy0 h'.2) hz0
          obtain ⟨xR, yR, hRxy, -, -, -⟩ := affine_of_not_test HJ hRon htest
          have HJ' : JacRep J (.affine xR yR) := hRxy ▸ HJ
          have hRon' : (Point.affine xR yR).OnCurve := hRxy ▸ hRon
          ihave taprootKey := jac_combine taprootKey_ptr J HRn $$ [KX KY KZ]
          · iframe
          -- `taprootKey.ToAffine()`.
          wp_apply (wpToAffine A B F taprootKey_ptr J xR yR HJ' hRon'.1 hRon'.2.1)
            $$ [$taprootKey] as ⟨%fx, %fy, %fz, taprootKey, %HXY⟩
          obtain ⟨hXn, hYn, hX, hY⟩ := HXY
          have hky : (secp256k1.v4.PublicKey.mk fx fy).y' = fy := rfl
          iStructNamedPrefix taprootKey "K"
          try wp_auto
          -- `q := btcec.NewPublicKey(&taprootKey.X, &taprootKey.Y)`.
          wp_apply (wpBtcecNewPublicKey _ _ fx fy (DFrac.own 1) (DFrac.own 1)) $$ [$KX $KY]
            as %qk ⟨KX, KY, Hq⟩
          try wp_auto
          -- `copy(outputKey[:], schnorr.SerializePubKey(q))`.
          rw [slice_arrayIndexRef_zero32]
          wp_apply (wpSchnorrSerializePubKey B qk (secp256k1.v4.PublicKey.mk fx fy) (DFrac.own 1)
            hXn hYn) $$ [$Hq] as %sp ⟨Hq, Hsp⟩
          try simp only
          ihave Hok := slice_array (GF := GF) outputKey_ptr 32 (zero_val (GoArray w8 32))
            (by decide) $$ outputKey
          wp_apply (wp_slice_copy (V := w8) _ _ sp (ofU8 (bytesOfNat 32 (fvNat fx)))
            (DFrac.own 1)) $$ [$Hok $Hsp] as %n ⟨-, Hok, -⟩
          have hcopy : (ofU8 (bytesOfNat 32 (fvNat fx))).take
              (List.replicate 32 (zero_val w8)).length ++
              (List.replicate 32 (zero_val w8)).drop (ofU8 (bytesOfNat 32 (fvNat fx))).length =
              ofU8 (bytesOfNat 32 (fvNat fx)) := by
            have h32 : (ofU8 (bytesOfNat 32 (fvNat fx))).length = 32 := by simp [ofU8]
            rw [List.length_replicate, h32, List.take_of_length_le (le_of_eq h32),
              List.drop_of_length_le (by simp), List.append_nil]
          rw [hcopy]
          ihave outputKey := array_of_slice outputKey_ptr _ $$ Hok
          try wp_auto
          -- `yIsOdd = q.SerializeCompressed()[0] == 0x03`.
          wp_apply (wpSerializeCompressedPtr B qk (secp256k1.v4.PublicKey.mk fx fy) (DFrac.own 1)
            hXn hYn) $$ [$Hq] as %sc ⟨Hq, Hsc⟩
          try simp only [hky]
          ihave %Hscl := ownSlice_len $$ Hsc
          have hscZ : sint.Z sc.len = 33 := by
            have h1 : sint.nat sc.len = 33 := by rw [← Hscl.1]; simp [ofU8]
            have h3 : (sint.Z sc.len).toNat = 33 := h1
            have h2 := Hscl.2
            omega
          have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sc.len :=
            ⟨by decide, by rw [hscZ]; decide⟩
          simp only [Hb0, _root_.and_self, ↓reduceIte]
          wp_apply (wp_load_slice_index sc (sint.Z (W64 0)) _ (DFrac.own 1)
            (if fvNat fy % 2 = 1 then W8 3 else W8 2) (by decide)) $$ [Hsc] as Hsc
          · iframe; ipureintro; rfl
          try wp_auto
          iapply HΦ
          iframe
          ipureintro
          rw [← hX, ← hY] at hRxy
          exact tweakOutcome_affine ht hRxy
    · simp only [hx0, _root_.decide_false]
      try wp_auto
      wp_apply (A.fieldIsZero _ J.Z' (DFrac.own 1) HJn.2.2) $$ [$KZ] as KZ
      by_cases hz0 : fvNat J.Z' = 0
      · -- `Z = 0`: the point at infinity.
        simp only [hz0, _root_.decide_true]
        try wp_auto
        have hQ := eq_infinity_of_test HJ hRon (Or.inr hz0)
        iapply HΦ
        iframe
        ipureintro
        exact tweakOutcome_infinity ht hQ
      · -- The test fails: `Q` is affine.
        simp only [hz0, _root_.decide_false]
        try wp_auto
        have htest : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) :=
          fun h => h.elim (fun h' => hx0 h'.1) hz0
        obtain ⟨xR, yR, hRxy, -, -, -⟩ := affine_of_not_test HJ hRon htest
        have HJ' : JacRep J (.affine xR yR) := hRxy ▸ HJ
        have hRon' : (Point.affine xR yR).OnCurve := hRxy ▸ hRon
        ihave taprootKey := jac_combine taprootKey_ptr J HRn $$ [KX KY KZ]
        · iframe
        -- `taprootKey.ToAffine()`.
        wp_apply (wpToAffine A B F taprootKey_ptr J xR yR HJ' hRon'.1 hRon'.2.1)
          $$ [$taprootKey] as ⟨%fx, %fy, %fz, taprootKey, %HXY⟩
        obtain ⟨hXn, hYn, hX, hY⟩ := HXY
        have hky : (secp256k1.v4.PublicKey.mk fx fy).y' = fy := rfl
        iStructNamedPrefix taprootKey "K"
        try wp_auto
        -- `q := btcec.NewPublicKey(&taprootKey.X, &taprootKey.Y)`.
        wp_apply (wpBtcecNewPublicKey _ _ fx fy (DFrac.own 1) (DFrac.own 1)) $$ [$KX $KY]
          as %qk ⟨KX, KY, Hq⟩
        try wp_auto
        -- `copy(outputKey[:], schnorr.SerializePubKey(q))`.
        rw [slice_arrayIndexRef_zero32]
        wp_apply (wpSchnorrSerializePubKey B qk (secp256k1.v4.PublicKey.mk fx fy) (DFrac.own 1)
          hXn hYn) $$ [$Hq] as %sp ⟨Hq, Hsp⟩
        try simp only
        ihave Hok := slice_array (GF := GF) outputKey_ptr 32 (zero_val (GoArray w8 32))
          (by decide) $$ outputKey
        wp_apply (wp_slice_copy (V := w8) _ _ sp (ofU8 (bytesOfNat 32 (fvNat fx)))
          (DFrac.own 1)) $$ [$Hok $Hsp] as %n ⟨-, Hok, -⟩
        have hcopy : (ofU8 (bytesOfNat 32 (fvNat fx))).take
            (List.replicate 32 (zero_val w8)).length ++
            (List.replicate 32 (zero_val w8)).drop (ofU8 (bytesOfNat 32 (fvNat fx))).length =
            ofU8 (bytesOfNat 32 (fvNat fx)) := by
          have h32 : (ofU8 (bytesOfNat 32 (fvNat fx))).length = 32 := by simp [ofU8]
          rw [List.length_replicate, h32, List.take_of_length_le (le_of_eq h32),
            List.drop_of_length_le (by simp), List.append_nil]
        rw [hcopy]
        ihave outputKey := array_of_slice outputKey_ptr _ $$ Hok
        try wp_auto
        -- `yIsOdd = q.SerializeCompressed()[0] == 0x03`.
        wp_apply (wpSerializeCompressedPtr B qk (secp256k1.v4.PublicKey.mk fx fy) (DFrac.own 1)
          hXn hYn) $$ [$Hq] as %sc ⟨Hq, Hsc⟩
        try simp only [hky]
        ihave %Hscl := ownSlice_len $$ Hsc
        have hscZ : sint.Z sc.len = 33 := by
          have h1 : sint.nat sc.len = 33 := by rw [← Hscl.1]; simp [ofU8]
          have h3 : (sint.Z sc.len).toNat = 33 := h1
          have h2 := Hscl.2
          omega
        have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sc.len :=
          ⟨by decide, by rw [hscZ]; decide⟩
        simp only [Hb0, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index sc (sint.Z (W64 0)) _ (DFrac.own 1)
          (if fvNat fy % 2 = 1 then W8 3 else W8 2) (by decide)) $$ [Hsc] as Hsc
        · iframe; ipureintro; rfl
        try wp_auto
        iapply HΦ
        iframe
        ipureintro
        rw [← hX, ← hY] at hRxy
        exact tweakOutcome_affine ht hRxy

/-- With the package variables of the two tweak errors, of `groupOrder` and
of `chainhash.TagTapTweak`, and a merkle root shorter than `2 ^ 63 - 32`
bytes, `scriptcrypto.TaprootOutputKey(internalKey, merkleRoot)` returns zeros
and a non-nil error if `parseXOnly` rejects the key, and otherwise the tweak
outcome of the lifted key under `t = int(tapTweak(key, root))`. -/
theorem wpTaprootOutputKey (C : ScriptCryptoContracts GF) (A : SecpArith GF)
    (B : SecpSchnorrArith GF) (G : SecpGroup GF) (CF : CurveFacts) (F : SchnorrFacts)
    (Hp : ParsePubKeyContract GF)
    [secp256k1.v4.ecdsa.Signature.TypeAssumptions]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.NewPublicKey []
      github_com.btcsuite.btcd.btcec.v2.NewPublicKey.impl]
    [FuncUnfold secp256k1.v4.NewPublicKey [] secp256k1.v4.NewPublicKey.impl]
    [github_com.btcsuite.btcd.chainhash.v2.Hash.TypeAssumptions]
    [FuncUnfold scriptcrypto.TaprootOutputKey [] scriptcrypto.TaprootOutputKey.impl]
    [FuncUnfold scriptcrypto.TapTweakHash [] scriptcrypto.TapTweakHash.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    [FuncUnfold scriptcrypto.taprootOutputKeyFromTweak []
      scriptcrypto.taprootOutputKeyFromTweak.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
      github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
      github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
    (stag sik smr : GoSlice) (internalKey merkleRoot : List w8) (dq : DFrac)
    (tweakError infinityError : GoInterface) (hsmall : merkleRoot.length + 32 < 2 ^ 63) :
    {{ (sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ tweakError ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ infinityError ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr github_com.btcsuite.btcd.chainhash.v2.TagTapTweak ↦□ stag ∗
        stag ↦*□ ofU8 tapTweakTag : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TaprootOutputKey [])) (Val #sik)) (Val #smr))
    {{ (key : GoArray w8 32) (odd : Bool) (err : GoInterface),
        RET (PairV (PairV #key #odd) #err);
        sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        ⌜match parseXOnly (toU8 internalKey) with
          | none => key = zeroKey ∧ odd = false ∧ err ≠ interface.nil
          | some P =>
            TweakOutcome P (natOfBytes (Script.Taproot.tapTweak (toU8 internalKey)
              (toU8 merkleRoot))) tweakError infinityError key odd err⌝ }} := by
  wp_start as ⟨Hik, Hmr, #Hte, #Hie, #Hgo, #Hg, #Htag⟩
  try wp_auto
  -- `if _, err := schnorr.ParsePubKey(internalKey); err != nil`.
  wp_apply (wpSchnorrParsePubKey Hp B.errorf sik internalKey dq) $$ [$Hik] as %key %err ⟨Hik, Hkey⟩
  cases hP : parseXOnly (toU8 internalKey) with
  | none =>
    simp only [parsedXKey, hP]
    icases Hkey with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok i =>
      try wp_auto
      iapply HΦ
      iframe
      ipureintro
      exact ⟨zeroVal_eq_zeroKey, rfl, Herr⟩
  | some P =>
    simp only [parsedXKey, hP]
    icases Hkey with ⟨%Herr, -⟩
    subst Herr
    have hl : internalKey.length = 32 := by
      rw [← length_toU8]
      by_contra h; rw [parseXOnly_eq_none_of_length_ne h] at hP; cases hP
    try wp_auto
    -- `TapTweakHash(internalKey, merkleRoot)`.
    wp_apply (wpTapTweakHash C sik smr stag internalKey merkleRoot dq
      (by rw [hl, Nat.add_comm]; exact hsmall))
      $$ [$Hik $Hmr] as ⟨Hik, Hmr⟩
    · isplitl []
      · iexact Hg
      · iexact Htag
    try wp_auto
    -- `taprootOutputKeyFromTweak(internalKey, h)`.
    wp_apply (wpTaprootOutputKeyFromTweak A B G CF F Hp sik internalKey
      (array.mk 32 (ofU8 (Script.Taproot.tapTweak (toU8 internalKey) (toU8 merkleRoot))))
      dq tweakError infinityError
      (by simp [ofU8, Script.Taproot.tapTweak_length]))
      $$ [$Hik] as %okey %odd %oerr ⟨Hik, %Hout⟩
    · isplitl []
      · iexact Hte
      isplitl []
      · iexact Hie
      · iexact Hgo
    try wp_auto
    have e : toU8 (array.mk 32 (ofU8 (Script.Taproot.tapTweak (toU8 internalKey)
        (toU8 merkleRoot))) : GoArray w8 32).arr =
        Script.Taproot.tapTweak (toU8 internalKey) (toU8 merkleRoot) :=
      toU8_ofU8 _
    rw [hP, e] at Hout
    iapply HΦ
    iframe
    ipureintro
    exact Hout

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

/-- `SecpEcdsaHyps`, `SecpSchnorrHyps` and `SecpTaprootHyps` give the
`taprootOutputKeyFromTweak` contract. -/
theorem taprootOutputKeyFromTweakContract_of (E : SecpEcdsaHyps GF) (S : SecpSchnorrHyps GF)
    (T : SecpTaprootHyps GF) : TaprootOutputKeyFromTweakContract GF := by
  have := E.fieldVal
  have := E.modNScalar
  have := E.jacobianPoint
  have := E.publicKey
  have := E.signature
  have := E.btcecParsePubKey_unfold
  have := S.scalarBelowOrder_unfold
  have := S.xParsePubKey_unfold
  have := S.serializePubKey_unfold
  have := S.scalarBaseMult_unfold
  have := S.addNonConst_unfold
  have := T.taprootOutputKeyFromTweak_unfold
  have := T.btcecNewPublicKey_unfold
  have := T.secpNewPublicKey_unfold
  intro sik internalKey tweak dq tweakError infinityError htl
  wp_start_folded as ⟨Hik, #Hte, #Hie⟩
  ihave #Hgo := S.groupOrder
  wp_apply (wpTaprootOutputKeyFromTweak E.arith S.arith E.group E.curve S.facts E.parsePubKey
    sik internalKey tweak dq tweakError infinityError htl)
    $$ [$Hik $Hte $Hie $Hgo] as %key %odd %err ⟨Hik, %Hout⟩
  iapply HΦ
  iframe
  ipureintro
  exact Hout

/-- `SecpEcdsaHyps`, `SecpSchnorrHyps`, `SecpTaprootHyps` and the tagged-hash
contract (all fields of `ScriptCryptoContracts`) give the `TaprootOutputKey`
contract. -/
theorem taprootOutputKeyContract_of (C : ScriptCryptoContracts GF) :
    TaprootOutputKeyContract GF := by
  have := C.secpEcdsa.fieldVal
  have := C.secpEcdsa.modNScalar
  have := C.secpEcdsa.jacobianPoint
  have := C.secpEcdsa.publicKey
  have := C.secpEcdsa.signature
  have := C.secpEcdsa.btcecParsePubKey_unfold
  have := C.secpSchnorr.hash
  have := C.secpSchnorr.scalarBelowOrder_unfold
  have := C.secpSchnorr.xParsePubKey_unfold
  have := C.secpSchnorr.serializePubKey_unfold
  have := C.secpSchnorr.scalarBaseMult_unfold
  have := C.secpSchnorr.addNonConst_unfold
  have := C.secpTaproot.taprootOutputKey_unfold
  have := C.secpTaproot.taprootOutputKeyFromTweak_unfold
  have := C.secpTaproot.tapTweakHash_unfold
  have := C.secpTaproot.taggedHash_unfold
  have := C.secpTaproot.btcecNewPublicKey_unfold
  have := C.secpTaproot.secpNewPublicKey_unfold
  obtain ⟨stag, Htg⟩ := C.secpTaproot.tagTapTweak
  intro sik smr internalKey merkleRoot dq tweakError infinityError hsmall
  wp_start_folded as ⟨Hik, Hmr, #Hte, #Hie⟩
  ihave #Hgo := C.secpSchnorr.groupOrder
  ihave ⟨#Hg, #Htag⟩ := Htg
  wp_apply (wpTaprootOutputKey C C.secpEcdsa.arith C.secpSchnorr.arith C.secpEcdsa.group
    C.secpEcdsa.curve C.secpSchnorr.facts C.secpEcdsa.parsePubKey
    stag sik smr internalKey merkleRoot dq tweakError infinityError hsmall)
    $$ [$Hik $Hmr $Hte $Hie $Hgo $Hg $Htag] as %key %odd %err ⟨Hik, Hmr, %Hout⟩
  iapply HΦ
  iframe
  ipureintro
  exact Hout

end
end TxscriptSecp

namespace TxscriptCrypto

open Iris

/-- `scriptcrypto.TaprootOutputKey` meets its contract, proved from the
`SecpEcdsaHyps`, `SecpSchnorrHyps` and `SecpTaprootHyps` fields and the
tagged-hash contract. -/
theorem ScriptCryptoContracts.taprootOutputKey [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (C : ScriptCryptoContracts GF) : TaprootOutputKeyContract GF :=
  TxscriptSecp.taprootOutputKeyContract_of C

/-- `scriptcrypto.taprootOutputKeyFromTweak` meets its contract, proved from
the `SecpEcdsaHyps`, `SecpSchnorrHyps` and `SecpTaprootHyps` fields. -/
theorem ScriptCryptoContracts.taprootOutputKeyFromTweak [GooseExts] [GooseSemantics]
    [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF]
    [go.Semantics] (C : ScriptCryptoContracts GF) : TaprootOutputKeyFromTweakContract GF :=
  TxscriptSecp.taprootOutputKeyFromTweakContract_of C.secpEcdsa C.secpSchnorr C.secpTaproot

end TxscriptCrypto
end Perennial
