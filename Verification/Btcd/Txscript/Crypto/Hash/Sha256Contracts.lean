import Txscript.Crypto.Hash.Sha256

/-!
  # The cryptographic trusted set with SHA-256 derived

  `ScriptCryptoSha256` holds the fields of
  `TxscriptCrypto.ScriptCryptoResidual` but `sum256`, and in its place the
  hypotheses of the SHA-256 proofs (`Sha256.lean`): the generic
  implementation is the one executed (`GenericSha256Executed`), the FIPS 140
  service indicator's specification (`RecordApprovedSpec`), the
  initialisation of `_K` (`sha256K`) and the code assumptions
  (`Sha256Code`). `ScriptCryptoSha256.residual` builds
  `ScriptCryptoResidual` (what `ExecHyps.cryptoStd` takes) and
  `ScriptCryptoSha256.contracts` the full structure, so every theorem stated
  over either holds under these hypotheses in place of `Sum256Contract`,
  unchanged.

  Checked claims:
  * `ScriptCryptoSha256.residual`, `ScriptCryptoSha256.contracts`: the two
    structures from `ScriptCryptoSha256`, with
    `sum256 := sum256Contract_of …`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash
namespace S256Go

/-- **The cryptographic trusted set with SHA-256 derived.** The fields of
`TxscriptCrypto.ScriptCryptoResidual` but `sum256`, and in its place the SHA-256
hypotheses: the generic implementation is the one executed, the FIPS service indicator's
specification, `_K`'s initialisation and the code assumptions. -/
structure ScriptCryptoSha256 [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- The generic SHA-256 is the one executed. -/
  sha256Generic : GenericSha256Executed
  /-- `crypto/internal/fips140.RecordApproved()` returns, with no resources. -/
  recordApproved : RecordApprovedSpec (GF := GF)
  /-- The package variable `_K` holds its initialiser's values. -/
  sha256K : ⊢ S256Go.sha256K (GF := GF)
  /-- Goose's translation of the generic SHA-256 is the code that runs. -/
  sha256Code : Sha256Code
  /-- The process environment: the run's `fips140` GODEBUG setting is not `only`. -/
  godebugFips140NotOnly : TxscriptHash.GodebugFips140NotOnly
  /-- `crypto/fips140`'s package variable `enabled` holds what its initialiser leaves. -/
  fips140Enabled : ⊢ TxscriptHash.Fips140EnabledInit (GF := GF)
  /-- Goose's translation of `crypto/sha1` is the code that runs. -/
  sha1Code : crypto.sha1.Assumptions
  /-- `chainhash.TaggedHash` is the BIP340 tagged hash. -/
  chainhashTaggedHash : TxscriptCrypto.ChainhashTaggedHashContract GF
  /-- Goose's translations of `x/crypto/ripemd160` and `scriptcrypto.Ripemd160` run. -/
  ripemd160Code : TxscriptHash.RipeGo.Ripemd160Code
  /-- The ECDSA leaves' hypotheses. -/
  secpEcdsa : TxscriptSecp.SecpEcdsaHyps GF
  /-- `scriptcrypto.SchnorrPubKeyParse` is `parseXOnly` success. -/
  schnorrPubKeyParse : TxscriptCrypto.SchnorrPubKeyParseContract GF
  /-- `scriptcrypto.SchnorrSignatureParse` is `schnorrSigParses`. -/
  schnorrSignatureParse : TxscriptCrypto.SchnorrSignatureParseContract GF
  /-- `scriptcrypto.SchnorrVerify` is BIP340 verification of a 32-byte hash. -/
  schnorrVerify : TxscriptCrypto.SchnorrVerifyContract GF
  /-- `scriptcrypto.TaprootOutputKey` is the BIP341 tweak, failing at infinity. -/
  taprootOutputKey : TxscriptCrypto.TaprootOutputKeyContract GF
  /-- `scriptcrypto.taprootOutputKeyFromTweak` is the tweak with a given hash. -/
  taprootOutputKeyFromTweak : TxscriptCrypto.TaprootOutputKeyFromTweakContract GF

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
  {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

/-- `TxscriptCrypto.ScriptCryptoResidual` from `ScriptCryptoSha256`: its `sum256` field is
`sum256Contract_of`. -/
theorem ScriptCryptoSha256.residual (R : ScriptCryptoSha256 GF) :
    TxscriptCrypto.ScriptCryptoResidual GF where
  sum256 := sum256Contract_of R.sha256Code R.sha256Generic R.recordApproved R.sha256K
  godebugFips140NotOnly := R.godebugFips140NotOnly
  fips140Enabled := R.fips140Enabled
  sha1Code := R.sha1Code
  chainhashTaggedHash := R.chainhashTaggedHash
  ripemd160Code := R.ripemd160Code
  secpEcdsa := R.secpEcdsa
  schnorrPubKeyParse := R.schnorrPubKeyParse
  schnorrSignatureParse := R.schnorrSignatureParse
  schnorrVerify := R.schnorrVerify
  taprootOutputKey := R.taprootOutputKey
  taprootOutputKeyFromTweak := R.taprootOutputKeyFromTweak

/-- `TxscriptCrypto.ScriptCryptoContracts` from `ScriptCryptoSha256` and the RIPEMD-160
tables. -/
theorem ScriptCryptoSha256.contracts (R : ScriptCryptoSha256 GF)
    (hT : ⊢ TxscriptHash.RipeGo.ripemdTables (GF := GF)) :
    TxscriptCrypto.ScriptCryptoContracts GF :=
  R.residual.contracts hT

end

end S256Go
end TxscriptHash
end Perennial
