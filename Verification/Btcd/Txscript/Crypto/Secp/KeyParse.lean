import Txscript.Crypto.Contracts
import Txscript.Crypto.Secp.EcdsaVerify

/-!
  # The public-key leaves from the key parser

  `scriptcrypto.ECDSAPubKeyParses` and `scriptcrypto.SchnorrPubKeyParse` call
  btcec's `ParsePubKey` and btcec's `schnorr.ParsePubKey`. Both are proved
  here from their bodies, the key parser contract `ParsePubKeyContract`
  (`secp256k1.ParsePubKey` is `parseSec1`) and a contract for `fmt.Errorf`
  (it returns a non-nil error).

  Checked claims:
  * `wpECDSAPubKeyParses`: `ECDSAPubKeyParsesContract`, and so
    `ScriptCryptoContracts.ecdsaPubKeyParses`.
  * `ErrorfContract` is stated for the x-only parser, whose proof is not
    finished.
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

section errorf
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `fmt.Errorf(format, args...)` returns a non-nil error. -/
def ErrorfContract : Prop :=
  ∀ (f : GoString) (args : GoSlice),
    {{ (True : IProp GF) }}
      (App (App (Val #(functions fmt.Errorf [])) (Val #f)) (Val #args))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ }}


end errorf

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
