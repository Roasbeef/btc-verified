import Txscript.Crypto.LaxDer
import Txscript.Crypto.Secp.EcdsaVerifyRS

/-!
  # `ECDSASignatureParses` and `ECDSAVerify`

  Since fork commit `06a0fee` both ECDSA entry points of the spend path are
  plain Go over the proved parser `parseDERLax` (`LaxDer.lean`):

  * `ECDSASignatureParses(sig)` is `p.parsed && ScalarInRange(p.r[:]) &&
    ScalarInRange(p.s[:])` for `p = parseDERLax(sig)`;
  * `ECDSAVerify(pubKey, sig, hash)` returns false unless that holds, and
    otherwise calls the trusted leaf `ECDSAVerifyRS(pubKey, hash, p.r,
    normalizeS(p.s))`.

  The triples follow the bodies, using `wpParseDERLax`, `wpScalarInRange`
  (on the slices `p.r[:]`, `p.s[:]` of the local struct's fields) and
  `wpNormalizeS`, and the one leaf contract `ECDSAVerifyRSContract`, whose
  range preconditions are exactly what the `ScalarInRange` checks and
  `normalizeS_mem` establish. Composed with `verifyEncoded_false_eq`, the
  verifier's result is the Lean rule's `Ecdsa.verifyEncoded false` for every
  signature: Core's lax parse, low-S normalisation and textbook ECDSA. The
  normalisation is done by the Go itself, so no group-law fact about
  `s ↦ n - s` is assumed.

  Checked claims:
  * `ecdsaSignatureParses_eq`: `ecdsaSignatureParses` is the parsed flag and
    the two range checks on the lax parse's 32-byte encodings.
  * `wpECDSASignatureParses`: the translated `ECDSASignatureParses` returns
    `ecdsaSignatureParses sig` and gives the slice back.
  * `wpECDSAVerify`: for a 32-byte hash, the translated `ECDSAVerify` returns
    `Ecdsa.verifyEncoded false pubKey sig hash` and gives the slices back.
-/

namespace BtcLean.Btcd.ScriptCrypto

open BtcLean.Secp256k1

/-- `ecdsaSignatureParses` is the parsed flag and both range checks on the
32-byte encodings of the lax parse's fields. -/
theorem ecdsaSignatureParses_eq (sig : List UInt8) :
    ecdsaSignatureParses sig =
      ((laxSignatureBytes (Der.parseLax sig)).2.2 &&
        scalarInRange (laxSignatureBytes (Der.parseLax sig)).1 &&
        scalarInRange (laxSignatureBytes (Der.parseLax sig)).2.1) := by
  unfold ecdsaSignatureParses
  cases h : Der.parseLax sig with
  | none => rfl
  | some rs =>
    obtain ⟨r, s⟩ := rs
    have hlt := Der.parseLax_lt h
    simp only [laxSignatureBytes, Bool.true_and, scalarInRange_bytesOfNat hlt.1,
      scalarInRange_bytesOfNat hlt.2]

/-- Both fields of a `laxSignatureBytes` are 32 bytes. -/
theorem laxSignatureBytes_length (o : Option (Nat × Nat)) :
    (laxSignatureBytes o).1.length = 32 ∧ (laxSignatureBytes o).2.1.length = 32 := by
  cases o with
  | none => exact ⟨bytesOfNat_length _ _, bytesOfNat_length _ _⟩
  | some rs => exact ⟨bytesOfNat_length _ _, bytesOfNat_length _ _⟩

end BtcLean.Btcd.ScriptCrypto

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [scriptcrypto.laxSignature.TypeAssumptions]

/-- Given read access to a slice holding `sig` and the initialized
`groupOrder`, the translated `ECDSASignatureParses` returns whether Core's lax
parser accepts `sig` with both values in `[1, n - 1]`, and gives the slice
back. -/
theorem wpECDSASignatureParses
    [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
    [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
    (s : GoSlice) (sig : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} sig ∗ globalAddr scriptcrypto.groupOrder ↦□
        (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions scriptcrypto.ECDSASignatureParses [])) (Val #s))
    {{ RET #(ecdsaSignatureParses (toU8 sig)); s ↦*{dq} sig }} := by
  wp_start as ⟨Hs, #Hg⟩
  wp_auto
  wp_apply wpParseDERLax s sig dq $$ [Hs Hg] as Hs
  · iframe; iexact Hg
  try wp_auto
  rw [ecdsaSignatureParses_eq]
  have hlen := laxSignatureBytes_length (Der.parseLax (toU8 sig))
  unfold laxSignatureOf
  generalize laxSignatureBytes (Der.parseLax (toU8 sig)) = B at hlen ⊢
  obtain ⟨rL, sL, pd⟩ := B
  simp only at hlen ⊢
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ p
  iStructNamed p
  cases pd
  · wp_auto
    try simp only [Bool.false_and]
    iapply HΦ $$ Hs
  · try wp_auto
    ihave Hrsl := slice_array (GF := GF) _ _ (array.mk 32 (ofU8 rL)) (by simp [hlen.1]) $$ r
    rw [slice_arrayIndexRef_zero]
    wp_apply wpScalarInRange _ (ofU8 rL) (DFrac.own 1) $$ [Hrsl Hg] as Hrsl
    · iframe; iexact Hg
    rw [toU8_ofU8]
    cases scalarInRange rL
    · wp_auto
      try simp only [Bool.false_and, Bool.true_and]
      iapply HΦ $$ Hs
    · try wp_auto
      ihave Hssl := slice_array (GF := GF) _ _ (array.mk 32 (ofU8 sL)) (by simp [hlen.2]) $$ s
      rw [slice_arrayIndexRef_zero]
      wp_apply wpScalarInRange _ (ofU8 sL) (DFrac.own 1) $$ [Hssl Hg] as Hssl
      · iframe; iexact Hg
      rw [toU8_ofU8]
      try simp only [Bool.true_and]
      iapply HΦ $$ Hs

/-- For a 32-byte hash, given read access to the key, signature and hash
slices and the initialized `groupOrder` and `halfOrder`, the translated
`ECDSAVerify` returns the Lean rule's `Ecdsa.verifyEncoded false`: Core's lax
parse, both values in `[1, n - 1]`, low-S normalisation and textbook ECDSA on
the SEC1 key; it gives the slices back. -/
theorem wpECDSAVerify
    [FuncUnfold scriptcrypto.ECDSAVerify [] scriptcrypto.ECDSAVerify.impl]
    [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
    [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
    [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
    [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
    (C : ScriptCryptoContracts GF) (spk ssig shash : GoSlice) (pubKey sig hash : List w8)
    (dq : DFrac) (hlen : hash.length = 32) :
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.halfOrder ↦□
          (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.ECDSAVerify [])) (Val #spk)) (Val #ssig))
        (Val #shash))
    {{ RET #(Ecdsa.verifyEncoded false (toU8 pubKey) (toU8 sig) (toU8 hash));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }} := by
  wp_start as ⟨Hpk, Hsig, Hh, #Hg, #Hho⟩
  rw [verifyEncoded_false_eq _ _ _ (by rw [length_toU8, hlen])]
  wp_auto
  wp_apply wpParseDERLax ssig sig dq $$ [Hsig Hg] as Hsig
  · iframe; iexact Hg
  try wp_auto
  unfold laxSignatureOf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ p
  cases hP : Der.parseLax (toU8 sig) with
  | none =>
    iStructNamed p
    wp_auto
    iapply HΦ
    iframe
  | some rs =>
    obtain ⟨r, s⟩ := rs
    have hlt := Der.parseLax_lt hP
    have hn : groupOrder < 256 ^ 32 := by decide
    simp only [laxSignatureBytes]
    iStructNamed p
    try wp_auto
    ihave Hrsl := slice_array (GF := GF) _ _ (array.mk 32 (ofU8 (bytesOfNat 32 r)))
      (by simp) $$ r
    rw [slice_arrayIndexRef_zero]
    wp_apply wpScalarInRange _ _ (DFrac.own 1) $$ [Hrsl Hg] as Hrsl
    · iframe; iexact Hg
    ihave r := array_of_slice _ _ $$ Hrsl
    rw [toU8_ofU8, scalarInRange_bytesOfNat hlt.1]
    by_cases hr : 0 < r
    swap
    · simp only [hr, decide_false, Bool.false_and]
      wp_auto
      iapply HΦ
      iframe
    simp only [hr, decide_true, Bool.true_and]
    try wp_auto
    ihave Hssl := slice_array (GF := GF) _ _ (array.mk 32 (ofU8 (bytesOfNat 32 s)))
      (by simp) $$ s
    rw [slice_arrayIndexRef_zero]
    wp_apply wpScalarInRange _ _ (DFrac.own 1) $$ [Hssl Hg] as Hssl
    · iframe; iexact Hg
    ihave s := array_of_slice _ _ $$ Hssl
    rw [toU8_ofU8, scalarInRange_bytesOfNat hlt.2]
    by_cases hs : 0 < s
    swap
    · simp only [hs, decide_false, Bool.false_and]
      wp_auto
      iapply HΦ
      iframe
    simp only [hs, decide_true, Bool.true_and]
    try wp_auto
    have Hsv : natOfBytes (toU8 (ofU8 (bytesOfNat 32 s))) = s := by
      rw [toU8_ofU8, natOfBytes_bytesOfNat (by omega)]
    have Hrv : natOfBytes (toU8 (ofU8 (bytesOfNat 32 r))) = r := by
      rw [toU8_ofU8, natOfBytes_bytesOfNat (by omega)]
    wp_apply wpNormalizeS (array.mk 32 (ofU8 (bytesOfNat 32 s))) (by simp)
      (by simp only; rw [Hsv]; exact hlt.2) $$ [Hho Hg]
    · isplitl
      · iexact Hho
      · iexact Hg
    simp only [Hsv]
    have hns := normalizeS_mem hs hlt.2
    have Hnv : natOfBytes (toU8 (ofU8 (bytesOfNat 32 (Ecdsa.normalizeS s)))) =
        Ecdsa.normalizeS s := by
      rw [toU8_ofU8, natOfBytes_bytesOfNat (by omega)]
    wp_apply (C.ecdsaVerifyRS spk shash pubKey hash (array.mk 32 (ofU8 (bytesOfNat 32 r)))
      (array.mk 32 (ofU8 (bytesOfNat 32 (Ecdsa.normalizeS s)))) dq hlen (by simp) (by simp)
      (by simp only; rw [Hrv]; omega) (by simp only; rw [Hrv]; exact hlt.1)
      (by simp only; rw [Hnv]; omega) (by simp only; rw [Hnv]; exact hns.2)) $$ [Hpk Hh]
      as ⟨Hpk, Hh⟩
    · iframe
    simp only [Hrv, Hnv]
    iapply HΦ
    iframe

end
end TxscriptCrypto
end Perennial
