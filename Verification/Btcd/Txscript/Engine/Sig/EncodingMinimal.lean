import Txscript.Engine.Sig.Encoding
import Txscript.Engine.FlagsMinimal

/-!
  # The encoding checks with every policy bit but MINIMALDATA clear

  The three `…_of_policyOff` lemmas of `Encoding.lean` read only LOW_S,
  STRICTENC and WITNESS_PUBKEYTYPE. They hold under the weaker
  `PolicyOffMinimal` (`FlagsMinimal.lean`), which leaves MINIMALDATA free.

  Checked claims:
  * `checkSignatureEncoding_of_policyOffMinimal`,
    `checkHashTypeEncoding_of_policyOffMinimal`,
    `checkPubKeyEncoding_of_policyOffMinimal`: the statements of the
    `…_of_policyOff` lemmas under `PolicyOffMinimal`.
  * `checkSignatureEncoding_of_sigPolicyOff`,
    `checkHashTypeEncoding_of_sigPolicyOff`,
    `checkPubKeyEncoding_of_sigPolicyOff`: the same under `SigPolicyOff`, the
    six signature policy bits clear.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

/-- Under `PolicyOffMinimal`, `checkSignatureEncoding` on the signature
without its hash-type byte fails exactly when DERSIG is set and BIP66 rejects
the signature followed by any hash-type byte `h`. -/
theorem checkSignatureEncoding_of_policyOffMinimal {flags : BitVec 32}
    (hpol : PolicyOffMinimal flags) (sig : List UInt8) (h : UInt8) :
    checkSignatureEncoding flags sig =
      if hasFlagBit flags flagDERSignatures &&
          !_root_.BtcLean.Script.isValidSignatureEncoding (sig ++ [h]) then .error .sigDer
      else .ok () := by
  have hlow : hasFlagBit flags flagLowS = false := hpol _ (by decide)
  have hstrict : hasFlagBit flags flagStrictEncoding = false := hpol _ (by decide)
  cases hder : hasFlagBit flags flagDERSignatures
  · rw [checkSignatureEncoding_of_gate_off sig hder hlow hstrict]
    rfl
  · rw [checkSignatureEncoding_eq flags sig h hlow (.inl hder)]
    cases _root_.BtcLean.Script.isValidSignatureEncoding (sig ++ [h]) <;> rfl

/-- Under `PolicyOffMinimal`, `checkHashTypeEncoding` succeeds. -/
theorem checkHashTypeEncoding_of_policyOffMinimal {flags : BitVec 32}
    (hpol : PolicyOffMinimal flags) (hashType : UInt32) :
    checkHashTypeEncoding flags hashType = .ok () :=
  checkHashTypeEncoding_of_strictEncoding_off (hpol _ (by decide)) hashType

/-- Under `PolicyOffMinimal`, `checkPubKeyEncoding` succeeds. -/
theorem checkPubKeyEncoding_of_policyOffMinimal {flags : BitVec 32}
    (hpol : PolicyOffMinimal flags) (witnessV0Active : Bool) (pubKey : List UInt8) :
    checkPubKeyEncoding flags witnessV0Active pubKey = .ok () :=
  checkPubKeyEncoding_of_policy_off (hpol _ (by decide)) (hpol _ (by decide)) witnessV0Active
    pubKey

/-- Under `SigPolicyOff`, `checkSignatureEncoding` on the signature without
its hash-type byte fails exactly when DERSIG is set and BIP66 rejects the
signature followed by any hash-type byte `h`. -/
theorem checkSignatureEncoding_of_sigPolicyOff {flags : BitVec 32}
    (hpol : SigPolicyOff flags) (sig : List UInt8) (h : UInt8) :
    checkSignatureEncoding flags sig =
      if hasFlagBit flags flagDERSignatures &&
          !_root_.BtcLean.Script.isValidSignatureEncoding (sig ++ [h]) then .error .sigDer
      else .ok () := by
  have hlow : hasFlagBit flags flagLowS = false := hpol _ (by decide)
  have hstrict : hasFlagBit flags flagStrictEncoding = false := hpol _ (by decide)
  cases hder : hasFlagBit flags flagDERSignatures
  · rw [checkSignatureEncoding_of_gate_off sig hder hlow hstrict]
    rfl
  · rw [checkSignatureEncoding_eq flags sig h hlow (.inl hder)]
    cases _root_.BtcLean.Script.isValidSignatureEncoding (sig ++ [h]) <;> rfl

/-- Under `SigPolicyOff`, `checkHashTypeEncoding` succeeds. -/
theorem checkHashTypeEncoding_of_sigPolicyOff {flags : BitVec 32}
    (hpol : SigPolicyOff flags) (hashType : UInt32) :
    checkHashTypeEncoding flags hashType = .ok () :=
  checkHashTypeEncoding_of_strictEncoding_off (hpol _ (by decide)) hashType

/-- Under `SigPolicyOff`, `checkPubKeyEncoding` succeeds. -/
theorem checkPubKeyEncoding_of_sigPolicyOff {flags : BitVec 32}
    (hpol : SigPolicyOff flags) (witnessV0Active : Bool) (pubKey : List UInt8) :
    checkPubKeyEncoding flags witnessV0Active pubKey = .ok () :=
  checkPubKeyEncoding_of_policy_off (hpol _ (by decide)) (hpol _ (by decide)) witnessV0Active
    pubKey

end Sig
end TxscriptEngine
end Perennial
