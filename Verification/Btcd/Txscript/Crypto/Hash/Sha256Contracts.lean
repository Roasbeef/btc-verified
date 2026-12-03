import Txscript.Crypto.Hash.TaggedHash

/-!
  # The cryptographic trusted set with SHA-256 derived

  `ScriptCryptoSha256` holds the fields of
  `TxscriptCrypto.ScriptCryptoResidual` but `sum256`, and in its place the
  hypotheses of the SHA-256 proofs (`Sha256.lean`): the generic
  implementation is the one executed (`GenericSha256Executed`), the FIPS 140
  service indicator's specification (`RecordApprovedSpec`), the
  initialisation of `_K` (`sha256K`) and the code assumptions
  (`Sha256Code`). In place of `ChainhashTaggedHashContract` it holds what
  `chainhash.TaggedHash` is proved from (`TaggedHash.lean`): the
  translated body, the type facts of `chainhash.Hash`, `NewHashContract`
  and that the tag cache `precomputedTags` holds SHA-256 hashes.
  `ScriptCryptoSha256.residual` builds
  `ScriptCryptoResidual` (what `ExecHyps.cryptoStd` takes) and
  `ScriptCryptoSha256.contracts` the full structure, so every theorem stated
  over either holds under these hypotheses in place of `Sum256Contract`,
  unchanged.

  Checked claims:
  * `ScriptCryptoSha256.residual`, `ScriptCryptoSha256.contracts`: the two
    structures from `ScriptCryptoSha256`, with
    `sum256 := sum256Contract_of …` and
    `chainhashTaggedHash := chainhashTaggedHashContract_of …`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptHash
namespace S256Go

/-- **The cryptographic trusted set with SHA-256 derived.** The fields of
`TxscriptCrypto.ScriptCryptoResidual` but `sum256` and `chainhashTaggedHash`, and in their
place the SHA-256 hypotheses (the generic implementation is the one executed, the FIPS service
indicator's specification, `_K`'s initialisation and the code assumptions) and what
`chainhash.TaggedHash` is proved from beside them. -/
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
  /-- `chainhash.TaggedHash` unfolds to its translated body. -/
  taggedHashUnfold : FuncUnfold chainhash.v2.TaggedHash [] chainhash.v2.TaggedHash.impl
  /-- The type facts of `chainhash.Hash`. -/
  hashType : chainhash.v2.Hash.TypeAssumptions
  /-- `chainhash.NewHash` on 32 bytes returns a fresh `Hash` holding them. -/
  newHash : NewHashContract GF
  /-- The package variable `chainhash.precomputedTags` holds SHA-256 hashes of its keys. -/
  precomputedTags : ⊢ precomputedTagsSha256 (GF := GF)
  /-- Goose's translations of `x/crypto/ripemd160` and `scriptcrypto.Ripemd160` run. -/
  ripemd160Code : TxscriptHash.RipeGo.Ripemd160Code
  /-- The ECDSA leaves' hypotheses. -/
  secpEcdsa : TxscriptSecp.SecpEcdsaHyps GF
  /-- What the three Schnorr functions are proved from (as `ScriptCryptoContracts.secpSchnorr`). -/
  secpSchnorr : TxscriptSecp.SecpSchnorrHyps GF
  /-- What the two taproot output-key functions are proved from (as
  `ScriptCryptoContracts.secpTaproot`). -/
  secpTaproot : TxscriptSecp.SecpTaprootHyps GF

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
  {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

/-- `TxscriptCrypto.ScriptCryptoResidual` from `ScriptCryptoSha256`: its `sum256` field is
`sum256Contract_of` and its `chainhashTaggedHash` field `chainhashTaggedHashContract_of`. -/
theorem ScriptCryptoSha256.residual (R : ScriptCryptoSha256 GF) :
    TxscriptCrypto.ScriptCryptoResidual GF :=
  have := R.taggedHashUnfold
  have := R.hashType
  { sum256 := sum256Contract_of R.sha256Code R.sha256Generic R.recordApproved R.sha256K
    godebugFips140NotOnly := R.godebugFips140NotOnly
    fips140Enabled := R.fips140Enabled
    sha1Code := R.sha1Code
    chainhashTaggedHash := chainhashTaggedHashContract_of R.sha256Code R.sha256Generic
      R.recordApproved R.sha256K R.newHash R.precomputedTags
    ripemd160Code := R.ripemd160Code
    secpEcdsa := R.secpEcdsa
    secpSchnorr := R.secpSchnorr
    secpTaproot := R.secpTaproot }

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
