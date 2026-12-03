import Txscript.Crypto.Hash.TaggedHash

/-!
  # The cryptographic trusted set with SHA-256 derived

  `ScriptCryptoSha256` holds the fields of
  `TxscriptCrypto.ScriptCryptoResidual` but `sum256`, and in its place the
  hypotheses of the SHA-256 proofs (`Sha256.lean`): the generic
  implementation is the one executed (`GenericSha256Executed`), the FIPS 140
  service indicator's specification (`RecordApprovedSpec`) and the code
  assumptions (`Sha256Code`). In place of `ChainhashTaggedHashContract` it
  holds the code assumptions `chainhash.TaggedHash` is proved from
  (`TaggedHash.lean`): the translated bodies of `TaggedHash` and `NewHash`.
  The two package-state facts those proofs also need, `_K` holding the
  round constants (`sha256K`) and the tag cache holding SHA-256 hashes
  (`precomputedTagsSha256`), are not fields: they are part of
  `TxscriptInit.SpendPathGlobals`, which `TxscriptInit.wpSpendPathInit`
  proves the translated package initialisation establishes, and are
  parameters of `ScriptCryptoSha256.residual`, which builds
  `ScriptCryptoResidual` (what `ExecHyps.cryptoStd` takes), and of
  `ScriptCryptoSha256.contracts`, which builds the full structure. Every
  theorem stated over either holds under these hypotheses in place of
  `Sum256Contract`, unchanged.

  Checked claims:
  * `ScriptCryptoSha256.residual`, `ScriptCryptoSha256.contracts`: the two
    structures from `ScriptCryptoSha256` and the two package-state facts,
    with `sum256 := sum256Contract_of …` and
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
indicator's specification and the code assumptions) and the translated bodies
`chainhash.TaggedHash` is proved from. -/
structure ScriptCryptoSha256 [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- The generic SHA-256 is the one executed. -/
  sha256Generic : GenericSha256Executed
  /-- `crypto/internal/fips140.RecordApproved()` returns, with no resources. -/
  recordApproved : RecordApprovedSpec (GF := GF)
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
  /-- `chainhash.NewHash` unfolds to its translated body. -/
  newHashUnfold : FuncUnfold chainhash.v2.NewHash [] chainhash.v2.NewHash.impl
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

/-- `TxscriptCrypto.ScriptCryptoResidual` from `ScriptCryptoSha256`, `_K` holding the round
constants and the tag cache holding SHA-256 hashes: its `sum256` field is `sum256Contract_of`
and its `chainhashTaggedHash` field `chainhashTaggedHashContract_of`. -/
theorem ScriptCryptoSha256.residual (R : ScriptCryptoSha256 GF) (hK : ⊢ S256Go.sha256K (GF := GF))
    (hT : ⊢ precomputedTagsSha256 (GF := GF)) :
    TxscriptCrypto.ScriptCryptoResidual GF :=
  have := R.taggedHashUnfold
  have := R.newHashUnfold
  have := R.secpSchnorr.hash
  { sum256 := sum256Contract_of R.sha256Code R.sha256Generic R.recordApproved hK
    godebugFips140NotOnly := R.godebugFips140NotOnly
    fips140Enabled := R.fips140Enabled
    sha1Code := R.sha1Code
    chainhashTaggedHash := chainhashTaggedHashContract_of R.sha256Code R.sha256Generic
      R.recordApproved hK hT
    ripemd160Code := R.ripemd160Code
    secpEcdsa := R.secpEcdsa
    secpSchnorr := R.secpSchnorr
    secpTaproot := R.secpTaproot }

/-- `TxscriptCrypto.ScriptCryptoContracts` from `ScriptCryptoSha256`, `_K` holding the round
constants, the tag cache holding SHA-256 hashes and the RIPEMD-160 tables. -/
theorem ScriptCryptoSha256.contracts (R : ScriptCryptoSha256 GF)
    (hK : ⊢ S256Go.sha256K (GF := GF)) (hT : ⊢ precomputedTagsSha256 (GF := GF))
    (hR : ⊢ TxscriptHash.RipeGo.ripemdTables (GF := GF)) :
    TxscriptCrypto.ScriptCryptoContracts GF :=
  (R.residual hK hT).contracts hR

end

end S256Go
end TxscriptHash
end Perennial
