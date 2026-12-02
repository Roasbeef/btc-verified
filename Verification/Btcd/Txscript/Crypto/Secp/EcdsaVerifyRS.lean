import Txscript.Crypto.Contracts
import Txscript.Crypto.Secp.EcdsaVerify
import Txscript.Crypto.Secp.Hyps

/-!
  # `scriptcrypto.ECDSAVerifyRS` from secp256k1/v4

  The ECDSA leaf of the spend path is no longer assumed: the fork's
  `ECDSAVerifyRS` (btcec's `ParsePubKey`, `ModNScalar.SetBytes` and `IsZero`
  on `r` and `s`, btcec's `ecdsa.NewSignature`, dcrd's `Signature.Verify`) is
  proved to meet `ECDSAVerifyRSContract` from `SecpEcdsaHyps`: the translated
  code, the field, scalar and group contracts, the key parser as
  `parseSec1`, the package variable `orderAsFieldVal`, and `CurveFacts`.

  Checked claims:
  * `wpECDSAVerifyRS`: for a 32-byte hash and `r`, `s` in `[1, n - 1]`, the
    body returns `ecdsaVerifyRS`.
  * `ecdsaVerifyRSContract_of`: `SecpEcdsaHyps` gives `ECDSAVerifyRSContract`.
  * `ScriptCryptoContracts.ecdsaVerifyRS`: so does every `ScriptCryptoContracts`.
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

/-- The fork's `scriptcrypto.ECDSAVerifyRS(pubKey, hash, r, s)`, for a 32-byte
hash and `r`, `s` in `[1, n - 1]`, returns `ecdsaVerifyRS`: it parses the key
with btcec (`ParsePubKeyContract`), loads `r` and `s` into scalars and runs
dcrd's `Signature.Verify` (`wpVerify`). -/
theorem wpECDSAVerifyRS (A : SecpArith GF) (G : SecpGroup GF) (F : CurveFacts)
    (Hp : ParsePubKeyContract GF)
    [FuncUnfold github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAVerifyRS []
      github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAVerifyRS.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature []
      github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature.impl]
    [FuncUnfold secp256k1.v4.ecdsa.NewSignature [] secp256k1.v4.ecdsa.NewSignature.impl]
    [FuncUnfold secp256k1.v4.ecdsa.modNScalarToField [] secp256k1.v4.ecdsa.modNScalarToField.impl]
    [FuncUnfold secp256k1.v4.inverseFermat [] secp256k1.v4.inverseFermat.impl]
    (ord : secp256k1.v4.FieldVal) (hord : FvNorm ord) (hordv : fvNat ord = groupOrder)
    (spk shash : GoSlice) (pubKey hash : List w8) (r s : GoArray w8 32) (dq : DFrac)
    (hlen : hash.length = 32) (hrl : r.arr.length = 32) (hsl : s.arr.length = 32)
    (hr1 : 1 ≤ natOfBytes (toU8 r.arr)) (hrn : natOfBytes (toU8 r.arr) < groupOrder)
    (hs1 : 1 ≤ natOfBytes (toU8 s.arr)) (hsn : natOfBytes (toU8 s.arr) < groupOrder) :
    {{ (spk ↦*{dq} pubKey ∗ shash ↦*{dq} hash ∗
        globalAddr secp256k1.v4.ecdsa.orderAsFieldVal ↦□ ord : IProp GF) }}
      (App (App (App (App (Val #(functions
        github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAVerifyRS []))
        (Val #spk)) (Val #shash)) (Val #r)) (Val #s))
    {{ RET #(ecdsaVerifyRS (toU8 pubKey) (toU8 hash) (natOfBytes (toU8 r.arr))
          (natOfBytes (toU8 s.arr)));
        spk ↦*{dq} pubKey ∗ shash ↦*{dq} hash }} := by
  wp_start as ⟨Hpk, Hh, #Hord⟩
  wp_auto
  wp_apply (wpBtcecParsePubKey Hp spk pubKey dq) $$ [$Hpk] as %key %err ⟨Hpk, Hk⟩
  cases hP : parseSec1 (toU8 pubKey) with
  | none =>
    simp only [parsedKey, hP]
    icases Hk with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      try wp_auto
      rw [show ecdsaVerifyRS (toU8 pubKey) (toU8 hash) (natOfBytes (toU8 r.arr))
          (natOfBytes (toU8 s.arr)) = false by simp [ecdsaVerifyRS, hP]]
      iapply HΦ
      iframe
  | some P =>
    simp only [parsedKey, hP]
    icases Hk with ⟨%Herr, %k, Hkey, %hk⟩
    subst Herr
    try wp_auto
    wp_apply (A.scalarSetBytes rs_ptr r_ptr _ r (DFrac.own 1) hrl) $$ [$rs $r] as %rv ⟨rs, r, %Hrv⟩
    simp only [show ¬ groupOrder ≤ natOfBytes (toU8 r.arr) by omega, ↓reduceIte]
    try wp_auto
    wp_apply (A.scalarSetBytes ss_ptr s_ptr _ s (DFrac.own 1) hsl) $$ [$ss $s] as %sv ⟨ss, s, %Hsv⟩
    simp only [show ¬ groupOrder ≤ natOfBytes (toU8 s.arr) by omega, ↓reduceIte]
    try wp_auto
    have hrv : msNat rv = natOfBytes (toU8 r.arr) := by rw [Hrv.2, Nat.mod_eq_of_lt hrn]
    have hsv : msNat sv = natOfBytes (toU8 s.arr) := by rw [Hsv.2, Nat.mod_eq_of_lt hsn]
    wp_apply (A.scalarIsZero rs_ptr rv (DFrac.own 1) Hrv.1) $$ [$rs] as rs
    rw [hrv]
    simp only [show natOfBytes (toU8 r.arr) ≠ 0 by omega, _root_.decide_false]
    try wp_auto
    wp_apply (A.scalarIsZero ss_ptr sv (DFrac.own 1) Hsv.1) $$ [$ss] as ss
    rw [hsv]
    simp only [show natOfBytes (toU8 s.arr) ≠ 0 by omega, _root_.decide_false]
    try wp_auto
    wp_apply (wpBtcecNewSignature rs_ptr ss_ptr rv sv (DFrac.own 1) (DFrac.own 1)) $$ [$rs $ss]
      as %sig ⟨rs, ss, Hsig⟩
    wp_apply (wpVerify A G F sig key ⟨rv, sv⟩ k P shash hash (DFrac.own 1) (DFrac.own 1) dq ord
      Hrv.1 Hsv.1 hk (parseSec1_onCurve hP) hord hordv) $$ [$Hsig $Hkey $Hh $Hord]
      as ⟨Hsig, Hkey, Hh⟩
    have htake : hash.take 32 = hash := List.take_of_length_le (by omega)
    simp only [htake, hrv, hsv]
    rw [show ecdsaVerifyRS (toU8 pubKey) (toU8 hash) (natOfBytes (toU8 r.arr))
        (natOfBytes (toU8 s.arr)) = Ecdsa.verify P (natOfBytes (toU8 hash))
          (natOfBytes (toU8 r.arr)) (natOfBytes (toU8 s.arr)) by simp [ecdsaVerifyRS, hP]]
    try wp_auto
    iapply HΦ
    iframe

end

/-- `SecpEcdsaHyps` gives the former trusted ECDSA leaf `ECDSAVerifyRSContract`. -/
theorem ecdsaVerifyRSContract_of [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (H : SecpEcdsaHyps GF) : ECDSAVerifyRSContract GF := by
  have := H.fieldVal
  have := H.modNScalar
  have := H.jacobianPoint
  have := H.publicKey
  have := H.signature
  have := H.verifyRS_unfold
  have := H.btcecParsePubKey_unfold
  have := H.btcecNewSignature_unfold
  have := H.newSignature_unfold
  have := H.modNScalarToField_unfold
  have := H.inverseFermat_unfold
  obtain ⟨ord, hord, hordv, Hord⟩ := H.orderAsFieldVal
  intro spk shash pubKey hash r s dq hlen hrl hsl hr1 hrn hs1 hsn
  wp_start_folded as ⟨Hpk, Hh⟩
  ihave #Hg := Hord
  wp_apply (wpECDSAVerifyRS H.arith H.group H.curve H.parsePubKey ord hord hordv spk shash
    pubKey hash r s dq hlen hrl hsl hr1 hrn hs1 hsn) $$ [$Hpk $Hh $Hg] as ⟨Hpk, Hh⟩
  iapply HΦ
  iframe

end TxscriptSecp

namespace TxscriptCrypto

open Iris

/-- `scriptcrypto.ECDSAVerifyRS` meets its contract, proved from the
`SecpEcdsaHyps` field. -/
theorem ScriptCryptoContracts.ecdsaVerifyRS [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (C : ScriptCryptoContracts GF) : ECDSAVerifyRSContract GF :=
  TxscriptSecp.ecdsaVerifyRSContract_of C.secpEcdsa

end TxscriptCrypto
end Perennial
