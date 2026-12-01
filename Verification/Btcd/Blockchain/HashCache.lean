import Blockchain.View
import Txscript.Sighash.NewTxSigHashes
import Txscript.Engine.Sig.Go.VerifySegwitV0

/-!
  # The sighash midstate the block validator builds from the view

  When the block validator runs without a `HashCache`, `checkBlockScripts`
  gives the work items of a transaction with a witness, under the witness
  flag, the midstate `txscript.NewTxSigHashes(tx.MsgTx(), utxoView)`:

  ```go
  func NewTxSigHashes(tx *wire.MsgTx, inputFetcher PrevOutputFetcher) *TxSigHashes {
      return newTxSigHashes(tx, fetchPrevOuts(tx, inputFetcher))
  }
  ```

  `wpNewTxSigHashes_view` proves that with the view holding the coins
  `coins` for the transaction's inputs this returns a non-`nil` cache built
  for the transaction and the coins' outputs (`ownTxSigHashes`), so the
  cache precondition `Sig.ownHashCache` of `wpValidateInput` holds for it.
  The proof composes `wpFetchPrevOuts` with the view's fetcher contract
  (`fetcherSpec_utxoView`) and `wpNewTxSigHashes`. A cache taken from a
  `HashCache` (a map keyed by txid behind a lock) is not covered.

  Checked claims:
  * `inputLookups_of_coins`: the view's lookups of the inputs are every
    coin's output, resolved.
  * `wpNewTxSigHashes_view`: the statement above.
  * `ownHashCache_of_built`: a non-`nil` cache built for the spend meets
    `Sig.ownHashCache`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash TxscriptCrypto TxscriptEngine

namespace BlockchainCheck
noncomputable section

/-- With the coins the view's coins of the inputs, the view's lookups of the
inputs, in input order, are the coins' outputs, all resolved. -/
theorem inputLookups_of_coins {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin}
    {tx : _root_.BtcLean.Tx} {coins : List _root_.BtcLean.Coin}
    (h : CoinsOfView view tx coins) :
    Setup.inputLookups (viewLookup view) tx =
      allPrevOuts (coins.map _root_.BtcLean.Coin.output) := by
  have h2 := congrArg (List.map (Option.map _root_.BtcLean.Coin.output)) h
  simp only [List.map_map] at h2
  simpa [Setup.inputLookups, allPrevOuts, viewLookup, Function.comp_def] using h2

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [blockchain.UtxoViewpointFacts] [blockchain.txoFlags.TypeAssumptions]
variable [blockchain.UtxoEntry.TypeAssumptions]

/-- `NewTxSigHashes(m, view)`, for a view holding the coins `coins` for the
inputs of the transaction at `m`, returns a non-`nil` cache built for the
transaction and the coins' outputs. -/
theorem wpNewTxSigHashes_view [encoding.binary.ByteOrder.TypeAssumptions]
    [FuncUnfold txscript.v2.NewTxSigHashes [] txscript.v2.NewTxSigHashes.impl]
    [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl]
    [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
    [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
    [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
    [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
    [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
    [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
    [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
    [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
    [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl]
    [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
    [OutPointKeyContract]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m vp : Loc)
    (le : encoding.binary.littleEndian)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (coins : List _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx)
    (hcoins : CoinsOfView view tx coins) :
    {{ (ownMsgTx m tx ∗ ownUtxoView vp view ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (Val #(functions txscript.v2.NewTxSigHashes [])) (Val #m))
        (Val #(interface.mkOk (go.GoType.PointerType blockchain.UtxoViewpoint.ty) #vp)))
    {{ (sh : Loc), RET #sh;
        ownTxSigHashes sh tx (coins.map _root_.BtcLean.Coin.output) ∗ ⌜sh ≠ null⌝ }} := by
  wp_start as ⟨#Htx, #Hv, #Hle⟩
  ihave #Hf := fetcherSpec_utxoView vp view $$ Hv
  wp_auto
  wp_apply (Setup.wpFetchPrevOuts m tx ⟨go.GoType.PointerType blockchain.UtxoViewpoint.ty, #vp⟩
    (viewLookup view)) $$ [] as %sl Hsl
  · isplitr
    · iexact Htx
    · iexact Hf
  ihave Hpo := Setup.fetched_ownPrevOuts sl _ $$ Hsl
  rw [inputLookups_of_coins hcoins]
  wp_apply (wpNewTxSigHashes C K m tx le sl (coins.map _root_.BtcLean.Coin.output)
    (by rw [List.length_map, length_of_coins hcoins])) $$ [Hpo] as %sh ⟨#Hsh, %Hnn⟩
  · isplitr
    · iexact Htx
    isplitl [Hpo]
    · iexact Hpo
    iexact Hle
  iapply HΦ
  iframe Hsh
  ipureintro; exact Hnn

/-- A non-`nil` cache built for the transaction and spent outputs meets the
cache precondition of the signature handlers and of `wpValidateInput`. -/
theorem ownHashCache_of_built (sh : Loc) (tx : _root_.BtcLean.Tx)
    (spent : List _root_.BtcLean.TxOut) (hnn : sh ≠ null) :
    ownTxSigHashes (GF := GF) sh tx spent ⊢ Sig.ownHashCache sh tx spent := by
  iintro H
  unfold Sig.ownHashCache
  simp only [hnn, ↓reduceIte]
  iexact H

end

end
end BlockchainCheck
end Perennial
