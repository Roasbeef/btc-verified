import Txscript.Crypto.Contracts

/-!
  # `ECDSAVerifyBER` and `ECDSAVerifyDER`

  Both wrappers call the trusted `ecdsaVerify` with the parser flag fixed:
  `false` for BER, `true` for DER. The triples here follow the translated
  bodies to that call; the contract `EcdsaVerifyContract` supplies the
  result `ecdsaVerify der` (Lean, `Spec.lean`).

  Whether that result is the Lean rule's `Ecdsa.verifyEncoded` is a separate,
  pure question, answered by `ecdsaVerify_eq_verifyEncoded_of_isStrict`: yes
  on every BIP66-strict signature with a 32-byte hash, given the group-law
  fact `VerifyNegSInvariant`; not in general (findings F1–F4, F6 in
  `README.md`). The composed triples `wpECDSAVerifyBER_verifyEncoded` and
  `wpECDSAVerifyDER_verifyEncoded` state the result as `verifyEncoded`
  under those hypotheses.

  Checked claims:
  * `wpECDSAVerifyBER`, `wpECDSAVerifyDER`: with read access to the three
    slices and a 32-byte hash, the wrappers return `ecdsaVerify false` and
    `ecdsaVerify true` of the bytes, and give the slices back.
  * `wpECDSAVerifyBER_verifyEncoded`, `wpECDSAVerifyDER_verifyEncoded`: on a
    BIP66-strict signature, given `VerifyNegSInvariant`, both return
    `Ecdsa.verifyEncoded` with `strictDer` false and true respectively.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- With read access to the key, signature and hash slices and a 32-byte hash,
the translated `ECDSAVerifyBER` returns the fork's BER verdict
`ecdsaVerify false` on their bytes and gives the slices back. -/
theorem wpECDSAVerifyBER
    [FuncUnfold scriptcrypto.ECDSAVerifyBER [] scriptcrypto.ECDSAVerifyBER.impl]
    (C : ScriptCryptoContracts GF) (spk ssig shash : GoSlice) (pubKey sig hash : List w8)
    (dq : DFrac) (hlen : hash.length = 32) :
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.ECDSAVerifyBER [])) (Val #spk)) (Val #ssig))
        (Val #shash))
    {{ RET #(ecdsaVerify false (toU8 pubKey) (toU8 sig) (toU8 hash));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }} := by
  wp_start as ⟨Hpk, Hsig, Hh⟩
  wp_auto
  wp_apply (C.ecdsaVerify spk ssig shash pubKey sig hash dq false hlen) $$ [Hpk Hsig Hh]
    as ⟨Hpk, Hsig, Hh⟩
  · iframe
  iapply HΦ
  iframe

/-- With read access to the key, signature and hash slices and a 32-byte hash,
the translated `ECDSAVerifyDER` returns the fork's DER verdict
`ecdsaVerify true` on their bytes and gives the slices back. -/
theorem wpECDSAVerifyDER
    [FuncUnfold scriptcrypto.ECDSAVerifyDER [] scriptcrypto.ECDSAVerifyDER.impl]
    (C : ScriptCryptoContracts GF) (spk ssig shash : GoSlice) (pubKey sig hash : List w8)
    (dq : DFrac) (hlen : hash.length = 32) :
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.ECDSAVerifyDER [])) (Val #spk)) (Val #ssig))
        (Val #shash))
    {{ RET #(ecdsaVerify true (toU8 pubKey) (toU8 sig) (toU8 hash));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }} := by
  wp_start as ⟨Hpk, Hsig, Hh⟩
  wp_auto
  wp_apply (C.ecdsaVerify spk ssig shash pubKey sig hash dq true hlen) $$ [Hpk Hsig Hh]
    as ⟨Hpk, Hsig, Hh⟩
  · iframe
  iapply HΦ
  iframe

/-- On a BIP66-strict signature with a 32-byte hash, and given that ECDSA
verification is invariant under `s ↦ n - s`, the translated `ECDSAVerifyBER`
returns the Lean rule's `Ecdsa.verifyEncoded false`. -/
theorem wpECDSAVerifyBER_verifyEncoded
    [FuncUnfold scriptcrypto.ECDSAVerifyBER [] scriptcrypto.ECDSAVerifyBER.impl]
    (C : ScriptCryptoContracts GF) (hneg : VerifyNegSInvariant)
    (spk ssig shash : GoSlice) (pubKey sig hash : List w8) (dq : DFrac) (hlen : hash.length = 32)
    (hstrict : Der.isStrict (toU8 sig) = true) :
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.ECDSAVerifyBER [])) (Val #spk)) (Val #ssig))
        (Val #shash))
    {{ RET #(Ecdsa.verifyEncoded false (toU8 pubKey) (toU8 sig) (toU8 hash));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }} := by
  rw [← ecdsaVerify_eq_verifyEncoded_of_isStrict hneg false false _ _ _ hstrict
    (by rw [length_toU8, hlen])]
  exact wpECDSAVerifyBER C spk ssig shash pubKey sig hash dq hlen

/-- On a BIP66-strict signature with a 32-byte hash, and given that ECDSA
verification is invariant under `s ↦ n - s`, the translated `ECDSAVerifyDER`
returns the Lean rule's `Ecdsa.verifyEncoded true`. -/
theorem wpECDSAVerifyDER_verifyEncoded
    [FuncUnfold scriptcrypto.ECDSAVerifyDER [] scriptcrypto.ECDSAVerifyDER.impl]
    (C : ScriptCryptoContracts GF) (hneg : VerifyNegSInvariant)
    (spk ssig shash : GoSlice) (pubKey sig hash : List w8) (dq : DFrac) (hlen : hash.length = 32)
    (hstrict : Der.isStrict (toU8 sig) = true) :
    {{ (spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash : IProp GF) }}
      (App (App (App (Val #(functions scriptcrypto.ECDSAVerifyDER [])) (Val #spk)) (Val #ssig))
        (Val #shash))
    {{ RET #(Ecdsa.verifyEncoded true (toU8 pubKey) (toU8 sig) (toU8 hash));
        spk ↦*{dq} pubKey ∗ ssig ↦*{dq} sig ∗ shash ↦*{dq} hash }} := by
  rw [← ecdsaVerify_eq_verifyEncoded_of_isStrict hneg true true _ _ _ hstrict
    (by rw [length_toU8, hlen])]
  exact wpECDSAVerifyDER C spk ssig shash pubKey sig hash dq hlen

end
end TxscriptCrypto
end Perennial
