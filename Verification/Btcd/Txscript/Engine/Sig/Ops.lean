import Txscript.Crypto.Spec
import BtcVerified.Script.Spend.Checker

/-!
  # The cryptographic and sighash calls of the signature opcodes

  The fork's signature opcodes reach cryptography and signature hashing only
  through the calls below. The Go-order models take them as one record of
  pure functions, `SigOps`, so that a model is the Go control flow alone and
  a later Perennial triple instantiates each field with the Lean function
  the corresponding Go call is proved (or contracted) to compute.

  | Field | Go call |
  | --- | --- |
  | `ecdsaPubKeyParses` | `scriptcrypto.ECDSAPubKeyParses` |
  | `ecdsaSignatureParses` | `scriptcrypto.ECDSASignatureParses` (no hash-type byte) |
  | `ecdsaVerify pk sig hash` | `scriptcrypto.ECDSAVerify(pubKey, sig, hash)` |
  | `legacySighash code hashType` | `calcSignatureHash(script, hashType, &vm.tx, vm.txIdx)` |
  | `witnessV0Sighash code hashType` | `calcWitnessSignatureHashRaw` on the script code; `none` for its error |
  | `schnorrPubKeyParses` | `scriptcrypto.SchnorrPubKeyParse(pubKey) == nil` |
  | `schnorrSignatureParses` | `scriptcrypto.SchnorrSignatureParse(sig) == nil` (64 bytes) |
  | `schnorrVerify pk sig hash` | `scriptcrypto.SchnorrVerify(pubKey, sig, hash)` |
  | `tapscriptSighash hashType pos` | `calcTaprootSignatureHashRaw` with the BIP342 options; `none` for its error |

  The tapscript sighash options are `WithBaseTapscriptVersion(codeSepPos,
  tapLeafHash)` and, when the input has one, `WithAnnex(annex)`.

  ## Assumptions modelled away

  * **The signature cache is transparent.** `checkSignature(sigCache, c)`
    returns `verifySigCheck(c)` whether or not a cache is present
    (`sigvalidate.go`: "with one, the result comes from
    (*SigCache).checkSignature, which returns the same value"). The models
    call the verifier directly; the triple for `checkSignature` must
    establish that the cache path returns the same Boolean.
  * **The hash cache is transparent.** The BIP143 and taproot sighashes are
    computed from `vm.hashCache` when present and from `newTxSigHashes`
    otherwise; the models use one function, and the sighash triples must show
    both midstates give it.
  * The tapscript hash type is the byte the signature carries (or `0`,
    `SIGHASH_DEFAULT`), as a `UInt8`; Go widens it to `SigHashType`.

  ## The Lean instantiation

  `SigOps.ofSpend sc annex leaf` is the instantiation the existing contracts
  and sighash proofs target: SEC1 parsing (`parseSec1`), Core's lax DER parse
  with both values nonzero (`Der.parseLax`; it returns values below `n`, so
  this is `ScalarInRange` of both), `Ecdsa.verifyEncoded false` (the fork's
  `ECDSAVerify` doc comment: lax parse, low-S normalisation, verify), the
  Lean `Sighash.legacy`, `Sighash.witnessV0` and `Sighash.taproot` of the
  spend (with the annex and the BIP342 extension of the tapleaf hash and
  code-separator position), x-only parsing (`parseXOnly`), the 64-byte
  Schnorr encoding check (`ScriptCrypto.schnorrSigParses`) and
  `Schnorr.verify`.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcVerified (Hash256)
open _root_.BtcVerified.Script (SpendContext)
open _root_.BtcVerified.Secp256k1

/-- The cryptographic and sighash calls of the signature opcodes, as pure
functions (module header). -/
structure SigOps where
  /-- `ECDSAPubKeyParses(pubKey)`. -/
  ecdsaPubKeyParses : List UInt8 → Bool
  /-- `ECDSASignatureParses(sig)`, on the signature without its hash-type
  byte. -/
  ecdsaSignatureParses : List UInt8 → Bool
  /-- `ECDSAVerify(pubKey, sig, hash)`, the signature without its hash-type
  byte. -/
  ecdsaVerify : (pubKey sig hash : List UInt8) → Bool
  /-- `calcSignatureHash(script, hashType, tx, idx)`. -/
  legacySighash : (scriptCode : List UInt8) → (hashType : UInt32) → List UInt8
  /-- `calcWitnessSignatureHashRaw(script, …, hashType, tx, idx, amount)`;
  `none` where it returns an error. -/
  witnessV0Sighash : (scriptCode : List UInt8) → (hashType : UInt32) → Option (List UInt8)
  /-- `SchnorrPubKeyParse(pubKey) == nil`. -/
  schnorrPubKeyParses : List UInt8 → Bool
  /-- `SchnorrSignatureParse(sig) == nil`, on 64 bytes. -/
  schnorrSignatureParses : List UInt8 → Bool
  /-- `SchnorrVerify(pubKey, sig, hash)`. -/
  schnorrVerify : (pubKey sig hash : List UInt8) → Bool
  /-- The tapscript `calcTaprootSignatureHashRaw` for a hash type and the
  code-separator position; `none` where it returns an error. -/
  tapscriptSighash : (hashType : UInt8) → (codeSepPos : UInt32) → Option (List UInt8)

/-- The lax DER parse succeeds with both values nonzero (the fork's
`ECDSASignatureParses`: `parseDERLax` parses and both values satisfy
`ScalarInRange`; the lax parser's values are already below `n`). -/
def laxSignatureParses (sig : List UInt8) : Bool :=
  match Der.parseLax sig with
  | some (r, s) => r != 0 && s != 0
  | none => false

/-- The instantiation of the calls the contracts and sighash proofs target,
for one spend, its annex and the executing leaf's tapleaf hash (module
header). -/
def SigOps.ofSpend (sc : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256) : SigOps where
  ecdsaPubKeyParses pk := (parseSec1 pk).isSome
  ecdsaSignatureParses := laxSignatureParses
  ecdsaVerify pk sig hash := Ecdsa.verifyEncoded false pk sig hash
  legacySighash code hashType := (_root_.BtcVerified.Script.Sighash.legacy code sc.tx sc.index hashType).bytes
  witnessV0Sighash code hashType :=
    some (_root_.BtcVerified.Script.Sighash.witnessV0 code sc.amount sc.tx sc.index hashType).bytes
  schnorrPubKeyParses pk := (parseXOnly pk).isSome
  schnorrSignatureParses := _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses
  schnorrVerify pk sig hash := Schnorr.verify pk hash sig
  tapscriptSighash hashType pos :=
    (_root_.BtcVerified.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index hashType annex
      (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes)

end Sig
end TxscriptEngine
end Perennial
