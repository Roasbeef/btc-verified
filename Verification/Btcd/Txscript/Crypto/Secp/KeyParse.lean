import Txscript.Crypto.Contracts
import Txscript.Crypto.Secp.EcdsaVerify
import Txscript.Crypto.Secp.SchnorrArith

/-!
  # The public-key leaves from the key parser

  `scriptcrypto.ECDSAPubKeyParses` and `scriptcrypto.SchnorrPubKeyParse` call
  btcec's `ParsePubKey` and btcec's `schnorr.ParsePubKey`. Both are proved
  here from their bodies, the key parser contract `ParsePubKeyContract`
  (`secp256k1.ParsePubKey` is `parseSec1`) and a contract for `fmt.Errorf`
  (`ErrorfContract`, `SchnorrArith.lean`: it returns a non-nil error). The
  x-only parser stores `0x02` and the 32 key bytes in a 33-byte array and
  parses that as a compressed SEC1 key.

  Checked claims:
  * `wpECDSAPubKeyParses`: `ECDSAPubKeyParsesContract`, and so
    `ScriptCryptoContracts.ecdsaPubKeyParses`.
  * `wpSchnorrParsePubKey`: btcec's `schnorr.ParsePubKey` returns
    `parsedXKey` (a key for the `parseXOnly` point and a nil error, or a
    non-nil error).
  * `wpSchnorrPubKeyParse`: `SchnorrPubKeyParseContract`.
  * `parseSec1_compressed_even`: `0x02 ‖ x` parses as `parseXOnly x`.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1
open github_com.decred.dcrd.dcrec
open TxscriptCrypto _root_.BtcLean.Btcd.ScriptCrypto

/-- The compressed encoding with the even tag parses as the x-only key. -/
theorem parseSec1_compressed_even (x : List UInt8) (h : x.length = 32) :
    parseSec1 (0x02 :: x) = parseXOnly x := by
  simp [parseSec1, parseXOnly, liftX, h]


/-- The prefix `0x02` and the 32 bytes of an x-only key, as `toU8` sees them. -/
theorem toU8_cons_two [GooseExts] (bs : List w8) : toU8 (W8 2 :: bs) = 0x02 :: toU8 bs := rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

/-- `scriptcrypto.ECDSAPubKeyParses` returns whether `parseSec1` accepts the
key, given the key parser contract. -/
theorem wpECDSAPubKeyParses (Hp : ParsePubKeyContract GF)
    [FuncUnfold github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAPubKeyParses []
      github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAPubKeyParses.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl] :
    ECDSAPubKeyParsesContract GF := by
  intro s pubKey dq
  wp_start as Hs
  wp_auto
  wp_apply (wpBtcecParsePubKey Hp s pubKey dq) $$ [$Hs] as %key %err ⟨Hs, Hk⟩
  cases hP : parseSec1 (toU8 pubKey) with
  | none =>
    simp only [parsedKey, hP]
    icases Hk with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      try wp_auto
      simp only [Option.isSome]
      iapply HΦ
      iframe
  | some P =>
    simp only [parsedKey, hP]
    icases Hk with ⟨%Herr, %k, Hkey, %hk⟩
    subst Herr
    try wp_auto
    simp only [Option.isSome]
    iapply HΦ
    iframe

omit [GooseSemantics] [secp256k1.v4.FieldVal.TypeAssumptions]
  [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- A slice over the whole 33-byte array at `l`, from index 0. -/
theorem slice_arrayIndexRef_zero33 (l : Loc) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 33 - W64 0) (W64 33 - W64 0) =
      slice.mk l (W64 33) (W64 33) := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
variable (GF) in
/-- What btcec's `schnorr.ParsePubKey` returns for the bytes `bytes`: a non-nil
error when `parseXOnly` rejects them, else a nil error and a fresh key
representing the lifted point. -/
noncomputable def parsedXKey (key : Loc) (err : GoInterface) (bytes : List UInt8) : IProp GF :=
  match parseXOnly bytes with
  | none => iprop(⌜err ≠ interface.nil⌝)
  | some P => iprop(⌜err = interface.nil⌝ ∗ ∃ k : secp256k1.v4.PublicKey, key ↦ k ∗ ⌜PubKeyRep k P⌝)

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- btcec's `schnorr.ParsePubKey(b)` returns `parsedXKey`: a nil error and a key
for the lifted point exactly when `parseXOnly` accepts `b`. -/
theorem wpSchnorrParsePubKey (Hp : ParsePubKeyContract GF) (He : ErrorfContract GF)
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
    (s : GoSlice) (bs : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val #(functions github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey [])) (Val #s))
    {{ (key : Loc) (err : GoInterface), RET (PairV #key #err); s ↦*{dq} bs ∗
        parsedXKey GF key err (toU8 bs) }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  wp_auto
  by_cases hnil : s = slice.nil
  · have h0 : bs.length = 0 := by rw [Hlen.1, hnil]; rfl
    simp only [hnil, decide_true]
    try wp_auto
    wp_apply (He _ slice.nil) as %e %He0
    try wp_auto
    iapply HΦ
    iframe
    simp only [parsedXKey, parseXOnly_eq_none_of_length_ne (by simp [h0] : (toU8 bs).length ≠ 32)]
    ipureintro
    exact He0
  · simp only [hnil, decide_false]
    try wp_auto
    by_cases hl : bs.length = 32
    · have heq : s.len = W64 32 := by
        have h1 := Hlen.1; rw [hl] at h1; word
      simp only [heq, decide_true, Bool.not_true]
      try wp_auto
      icases array_acc (V := w8) keyCompressed_ptr (sint.Z (W64 0)) (DFrac.own 1) 33
        (zero_val (GoArray w8 33)) (W8 0) (by decide) (by rfl) $$ keyCompressed
        with ⟨Hel, Hback⟩
      wp_auto
      ihave keyCompressed := Hback $$ Hel
      ihave Hsl := slice_array (GF := GF) keyCompressed_ptr 33 _
        (by simp only [List.length_set]; exact (by decide : (33 : Nat) < 2 ^ 63)) $$ keyCompressed
      have ha : (array.mk 33 ((zero_val (GoArray w8 33)).arr.set (sint.Z (W64 0)).toNat (W8 2)) :
          GoArray w8 33).arr = W8 2 :: List.replicate 32 (W8 0) := rfl
      rw [ha]
      have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 1) (W64 33)
        (slice.mk keyCompressed_ptr (W64 33) (W64 33)) (DFrac.own 1)
        (W8 2 :: List.replicate 32 (W8 0)) ⟨by decide, by decide, le_refl _⟩
      have e1 : slice.slice (slice.mk keyCompressed_ptr (W64 33) (W64 33)) w8 (W64 1) (W64 33) =
          slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) keyCompressed_ptr) (W64 33 - W64 1)
            (W64 33 - W64 1) := rfl
      have n1 : sint.nat (W64 1) = 1 := rfl
      have n33 : sint.nat (W64 33) = 33 := rfl
      rw [e1, n1, n33] at hsplit
      icases hsplit.1 $$ Hsl with ⟨H1, H2, H3⟩
      wp_apply (wp_slice_copy (V := w8) _ _ s bs dq) $$ [$H2 $Hs] as %n ⟨-, H2, Hs⟩
      have hsub : subslice 1 33 (W8 2 :: List.replicate 32 (W8 0)) = List.replicate 32 (W8 0) :=
        rfl
      have hcopy : bs.take (List.replicate 32 (W8 0)).length ++
          (List.replicate 32 (W8 0)).drop bs.length = bs := by
        simp [hl]
      have hjoin := ownSlice_slice (GF := GF) (V := w8) (W64 1) (W64 33)
        (slice.mk keyCompressed_ptr (W64 33) (W64 33)) (DFrac.own 1)
        (W8 2 :: bs) ⟨by decide, by decide, le_refl _⟩
      rw [e1, n1, n33] at hjoin
      have j1 : (W8 2 :: bs).take 1 = (W8 2 :: List.replicate 32 (W8 0)).take 1 := rfl
      have j2 : subslice 1 33 (W8 2 :: bs) = bs := by
        simp [subslice, List.take_of_length_le, hl]
      have j3 : (W8 2 :: bs).drop 33 = (W8 2 :: List.replicate 32 (W8 0)).drop 33 := by
        simp [hl]
      rw [j1, j2, j3] at hjoin
      rw [hsub, hcopy]
      ihave Hsl := hjoin.2 $$ [H1 H2 H3]
      · iframe
      try wp_auto
      rw [slice_arrayIndexRef_zero33]
      wp_apply (wpBtcecParsePubKey Hp (slice.mk keyCompressed_ptr (W64 33) (W64 33))
        (W8 2 :: bs) (DFrac.own 1)) $$ [$Hsl] as %key %err ⟨-, Hk⟩
      try wp_auto
      have hpk : parseSec1 (2 :: toU8 bs) = parseXOnly (toU8 bs) :=
        parseSec1_compressed_even _ (by simp [hl])
      cases hP : parseXOnly (toU8 bs) with
      | none =>
        simp only [parsedKey, toU8_cons_two, hpk, hP]
        icases Hk with %Herr
        iapply HΦ
        iframe
        simp only [parsedXKey, hP]
        ipureintro
        exact Herr
      | some P =>
        simp only [parsedKey, toU8_cons_two, hpk, hP]
        icases Hk with ⟨%Herr, %k, Hkey, %hk⟩
        iapply HΦ
        iframe
        simp only [parsedXKey, hP]
        isplitr
        · ipureintro; exact Herr
        iexists k
        iframe
        ipureintro
        exact hk
    · have hne : s.len ≠ W64 32 := by
        intro h; apply hl; rw [Hlen.1, h]; rfl
      simp only [hne, decide_false, Bool.not_false]
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
        [interface.mkOk go.int #(W64 32), interface.mkOk go.int #s.len]
      isplitr
      · ipureintro; rfl
      iintro %args -
      try wp_auto
      wp_apply (He _ _) as %e %He0
      try wp_auto
      iapply HΦ
      iframe
      simp only [parsedXKey,
        parseXOnly_eq_none_of_length_ne (by simpa using hl : (toU8 bs).length ≠ 32)]
      ipureintro
      exact He0

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- `scriptcrypto.SchnorrPubKeyParse` returns a nil error exactly when
`parseXOnly` accepts the key. -/
theorem wpSchnorrPubKeyParse (Hp : ParsePubKeyContract GF) (He : ErrorfContract GF)
    [FuncUnfold github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.SchnorrPubKeyParse []
      github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.SchnorrPubKeyParse.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
    [FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
      github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl] :
    SchnorrPubKeyParseContract GF := by
  intro s pubKey dq
  wp_start as Hs
  wp_auto
  wp_apply (wpSchnorrParsePubKey Hp He s pubKey dq) $$ [$Hs] as %key %err ⟨Hs, Hk⟩
  try wp_auto
  cases hP : parseXOnly (toU8 pubKey) with
  | none =>
    simp only [parsedXKey, hP]
    icases Hk with %Herr
    iapply HΦ
    iframe
    ipureintro
    simp [Herr]
  | some P =>
    simp only [parsedXKey, hP]
    icases Hk with ⟨%Herr, -⟩
    iapply HΦ
    iframe
    ipureintro
    simp [Herr]

end
end TxscriptSecp

namespace TxscriptCrypto

open Iris

/-- `scriptcrypto.ECDSAPubKeyParses` meets its contract, proved from the
`SecpEcdsaHyps` field. -/
theorem ScriptCryptoContracts.ecdsaPubKeyParses [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (C : ScriptCryptoContracts GF) : ECDSAPubKeyParsesContract GF := by
  have := C.secpEcdsa.fieldVal
  have := C.secpEcdsa.modNScalar
  have := C.secpEcdsa.jacobianPoint
  have := C.secpEcdsa.publicKey
  have := C.secpEcdsa.ecdsaPubKeyParses_unfold
  have := C.secpEcdsa.btcecParsePubKey_unfold
  exact TxscriptSecp.wpECDSAPubKeyParses C.secpEcdsa.parsePubKey

end TxscriptCrypto
end Perennial
