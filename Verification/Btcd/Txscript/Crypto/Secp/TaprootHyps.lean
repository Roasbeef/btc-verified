import Txscript.Crypto.Secp.SchnorrHyps

/-!
  # What the taproot output-key leaves rest on

  `SecpTaprootHyps` is what `TaprootOutputKey` and `taprootOutputKeyFromTweak`
  are proved from (`Taproot.lean`), together with `SecpEcdsaHyps`,
  `SecpSchnorrHyps` and the tagged-hash contract:

  * the translated code is the code that runs: the bodies of
    `scriptcrypto.TaprootOutputKey`, `taprootOutputKeyFromTweak`,
    `TapTweakHash` and `TaggedHash`, and of btcec's and secp256k1/v4's
    `NewPublicKey` (`wpBtcecNewPublicKey`, `Copy.lean`), as Goose translates
    them;
  * package state: `chainhash.TagTapTweak` holds the bytes of `"TapTweak"`.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI
open _root_.BtcLean _root_.BtcLean.Secp256k1
open _root_.BtcLean.Btcd.ScriptCrypto
open github_com.decred.dcrd.dcrec
open github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto

/-- What the taproot output-key leaves are proved from, beside
`SecpEcdsaHyps`, `SecpSchnorrHyps` and the tagged-hash contract. -/
structure SecpTaprootHyps [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- `scriptcrypto.TaprootOutputKey` unfolds to its body. -/
  [taprootOutputKey_unfold : FuncUnfold scriptcrypto.TaprootOutputKey []
    scriptcrypto.TaprootOutputKey.impl]
  /-- `scriptcrypto.taprootOutputKeyFromTweak` unfolds to its body. -/
  [taprootOutputKeyFromTweak_unfold : FuncUnfold scriptcrypto.taprootOutputKeyFromTweak []
    scriptcrypto.taprootOutputKeyFromTweak.impl]
  /-- `scriptcrypto.TapTweakHash` unfolds to its body. -/
  [tapTweakHash_unfold : FuncUnfold scriptcrypto.TapTweakHash [] scriptcrypto.TapTweakHash.impl]
  /-- `scriptcrypto.TaggedHash` unfolds to its body. -/
  [taggedHash_unfold : FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
  /-- btcec's `NewPublicKey` unfolds to its body. -/
  [btcecNewPublicKey_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.NewPublicKey []
    github_com.btcsuite.btcd.btcec.v2.NewPublicKey.impl]
  /-- secp256k1/v4's `NewPublicKey` unfolds to its body. -/
  [secpNewPublicKey_unfold : FuncUnfold secp256k1.v4.NewPublicKey []
    secp256k1.v4.NewPublicKey.impl]
  /-- The package variable `chainhash.TagTapTweak` holds the tag's bytes. -/
  tagTapTweak : ∃ stag : GoSlice,
    ⊢ (globalAddr github_com.btcsuite.btcd.chainhash.v2.TagTapTweak ↦□ stag ∗
      stag ↦*□ ofU8 tapTweakTag : IProp GF)

end TxscriptSecp
end Perennial
