import Txscript.Engine.Sig.Encoding
import Txscript.Engine.Sig.Stack
import Txscript.Engine.Sig.Ops
import Txscript.Engine.Sig.VerifyResult

/-!
  # The signature verifiers

  The fork's concrete verifier `sigVerifier` (`txscript/sigvalidate.go`,
  commit `9c971df`): a kind and the fields that kind uses. `SigVerifier` has
  one constructor per kind, carrying exactly those fields:

  * `base`: ECDSA over the legacy sighash, after removing the signature from
    the script code (`baseSigVerifier.Verify`);
  * `segwitV0`: ECDSA over the BIP143 sighash (`verifySegwitV0`);
  * `tapscript`: BIP340 over the BIP342 sighash (`verifyTapscript`);
  * `tapscriptUnknownKey`: a non-empty, non-32-byte tapscript key, which
    verifies (BIP342's upgradable key types);
  * `none`: the zero value, which panics when verified.

  The constructors are transcribed in Go's order:

  * `parseBaseSigAndPubkey`: split off the hash-type byte (the last byte),
    `checkHashTypeEncoding`, `checkSignatureEncoding` (on the signature
    without the hash-type byte), `checkPubKeyEncoding`, then
    `ECDSAPubKeyParses` and `ECDSASignatureParses`, each failure of the last
    two being `errECDSAParse`. It is only reached for a non-empty
    signature; on an empty one Go would index out of range (`panic`).
  * `newBaseSigVerifier`, `newBaseSegwitSigVerifier`: the same parse, then
    the script code `vm.subScript()`.
  * `parseTaprootSigAndPubKey`: `SchnorrPubKeyParse`, then a 64-byte
    signature (`SIGHASH_DEFAULT`) or a 65-byte one whose last byte is
    non-zero (that byte is the hash type and the first 64 bytes the
    signature), each checked with `SchnorrSignatureParse`; any other length
    is `ErrInvalidTaprootSigLen`.
  * `checkTapscriptPubKeyEncoding` (`Engine` method, fork commit `9c971df`):
    an empty key fails (`ErrTaprootPubkeyIsEmpty`), a key that is not 32
    bytes long fails under the DISCOURAGE_UPGRADEABLE_PUBKEYTYPE policy; the
    tapscript opcodes call it before they handle an empty signature.
  * `newBaseTapscriptSigVerifier`: a 32-byte key takes the taproot parse, any
    other key is an unknown key type (the opcodes have already applied
    `checkTapscriptPubKeyEncoding`).

  `removeSignature(script, sig)` is `findAndDelete(script, pushEncoding(sig))`
  with "did the length change" as the match flag (`findanddelete.go`); the
  legacy verifier ignores the flag, which `opcodeCheckSig` reads for the
  CONST_SCRIPTCODE policy before building the verifier; the
  fork's `findAndDelete` and `pushEncoding` are ports of Core's that Goose
  translates with bodies, and their triples must equal the Lean
  `findAndDelete` and `pushEncoding` used here.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (ExecState findAndDelete pushEncoding)

/-- The fork's `sigVerifier`, one constructor per kind (module header). -/
inductive SigVerifier where
  /-- `sigVerifierBase`: public key, signature without hash-type byte, full
  signature, script code, hash type. -/
  | base (pubKey sig fullSig subScript : List UInt8) (hashType : UInt32)
  /-- `sigVerifierSegwitV0`: the same fields. -/
  | segwitV0 (pubKey sig fullSig subScript : List UInt8) (hashType : UInt32)
  /-- `sigVerifierTapscript`: public key, 64-byte signature, full signature,
  hash type. -/
  | tapscript (pubKey sig fullSig : List UInt8) (hashType : UInt8)
  /-- `sigVerifierTapscriptUnknownKey`. -/
  | tapscriptUnknownKey
  /-- `sigVerifierNone`, the zero value. -/
  | none

/-- `removeSignature(scriptCode, sig)`: delete every push of the signature,
reporting whether anything was removed. -/
def removeSignature (scriptCode sig : List UInt8) : List UInt8 × Bool :=
  let result := findAndDelete scriptCode (pushEncoding sig)
  (result, result.length != scriptCode.length)

/-- `parseBaseSigAndPubkey(pkBytes, fullSigBytes, vm)`: the hash type, or the
first failing check (module header). -/
def parseBaseSigAndPubkey (ops : SigOps) (env : SigEnv) (pubKey fullSig : List UInt8) :
    Except SigError UInt32 :=
  match fullSig.getLast? with
  | Option.none => .error .panic
  | some last => do
    let hashType := last.toUInt32
    let sig := fullSig.dropLast
    checkHashTypeEncoding env.flags hashType
    checkSignatureEncoding env.flags sig
    checkPubKeyEncoding env.flags env.witnessV0Active pubKey
    if !ops.ecdsaPubKeyParses pubKey then .error .ecdsaParse
    else if !ops.ecdsaSignatureParses sig then .error .ecdsaParse
    else .ok hashType

/-- `newBaseSigVerifier`: the legacy ECDSA verifier over `vm.subScript()`. -/
def newBaseSigVerifier (ops : SigOps) (env : SigEnv) (s : ExecState) (pubKey fullSig : List UInt8) :
    Except SigError SigVerifier := do
  let hashType ← parseBaseSigAndPubkey ops env pubKey fullSig
  .ok (.base pubKey fullSig.dropLast fullSig (env.subScript s) hashType)

/-- `newBaseSegwitSigVerifier`: the BIP143 ECDSA verifier over
`vm.subScript()`. -/
def newBaseSegwitSigVerifier (ops : SigOps) (env : SigEnv) (s : ExecState)
    (pubKey fullSig : List UInt8) : Except SigError SigVerifier := do
  let hashType ← parseBaseSigAndPubkey ops env pubKey fullSig
  .ok (.segwitV0 pubKey fullSig.dropLast fullSig (env.subScript s) hashType)

/-- `parseTaprootSigAndPubKey(pkBytes, rawSig)`: the 64-byte signature and
the hash type, or the first failing check (module header). -/
def parseTaprootSigAndPubKey (ops : SigOps) (pubKey rawSig : List UInt8) :
    Except SigError (List UInt8 × UInt8) :=
  if !ops.schnorrPubKeyParses pubKey then .error .schnorrPubKey
  else if rawSig.length = 64 then
    if !ops.schnorrSignatureParses rawSig then .error .schnorrSignature else .ok (rawSig, 0)
  else if rawSig.length = 65 ∧ rawSig.getD 64 0 ≠ 0 then
    let hashType := rawSig.getD 64 0
    let sig := rawSig.take 64
    if !ops.schnorrSignatureParses sig then .error .schnorrSignature else .ok (sig, hashType)
  else .error .invalidTaprootSigLen

/-- `vm.checkTapscriptPubKeyEncoding(pkBytes)` (module header). -/
def checkTapscriptPubKeyEncoding (env : SigEnv) (pubKey : List UInt8) : Except SigError Unit :=
  if pubKey.length = 0 then .error .taprootPubkeyIsEmpty
  else if pubKey.length ≠ 32 ∧ env.hasFlag flagDiscourageUpgradeablePubkeyType = true then
    .error .discourageUpgradeablePubKeyType
  else .ok ()

/-- `newBaseTapscriptSigVerifier(pkBytes, rawSig, vm)` (module header). -/
def newBaseTapscriptSigVerifier (ops : SigOps) (pubKey rawSig : List UInt8) :
    Except SigError SigVerifier :=
  if pubKey.length = 32 then do
    let (sig, hashType) ← parseTaprootSigAndPubKey ops pubKey rawSig
    .ok (.tapscript pubKey sig rawSig hashType)
  else .ok .tapscriptUnknownKey

/-- `sigVerifier.Verify()`, given the taproot context's current
`codeSepPos`: compute the sighash and verify. A sighash error is an invalid
signature; the zero verifier panics. -/
def SigVerifier.verify (ops : SigOps) (codeSepPos : UInt32) : SigVerifier →
    Except SigError VerifyResult
  | .base pubKey sig fullSig subScript hashType =>
    let sigHash := ops.legacySighash (removeSignature subScript fullSig).1 hashType
    .ok ⟨ops.ecdsaVerify pubKey sig sigHash⟩
  | .segwitV0 pubKey sig _ subScript hashType =>
    match ops.witnessV0Sighash subScript hashType with
    | Option.none => .ok ⟨false⟩
    | some sigHash => .ok ⟨ops.ecdsaVerify pubKey sig sigHash⟩
  | .tapscript pubKey sig _ hashType =>
    match ops.tapscriptSighash hashType codeSepPos with
    | Option.none => .ok ⟨false⟩
    | some sigHash => .ok ⟨ops.schnorrVerify pubKey sig sigHash⟩
  | .tapscriptUnknownKey => .ok ⟨true⟩
  | .none => .error .panic

end Sig
end TxscriptEngine
end Perennial
