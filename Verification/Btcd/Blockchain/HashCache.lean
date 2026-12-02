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
  (`fetcherSpec_utxoView`) and `wpNewTxSigHashes`.

  With a `HashCache` (a map keyed by txid behind a lock) the validators store
  `NewTxSigHashes(tx, view)` under `tx.TxHash()` with `AddSigHashes` and read
  the entry under the txid back with `GetSigHashes`; another goroutine may
  have stored the entry, from its own view. `hashCacheEntry` is the invariant
  of the map's entries: an entry under `k` is a cache built for some
  transaction whose body has txid `k`, with the outputs a global assignment
  `outOf` names for its inputs. `hashCacheEntry_of_built` proves that what
  `AddSigHashes` stores meets it when the view's coins agree with `outOf`
  (`ViewAgrees`), and `ownHashCache_of_entry` that an entry under the spend's
  txid meets the cache precondition, when bodies with equal txids are equal.
  The methods themselves, their lock and map, are not proved.

  Checked claims:
  * `inputLookups_of_coins`: the view's lookups of the inputs are every
    coin's output, resolved.
  * `wpNewTxSigHashes_view`: the statement above.
  * `ownHashCache_of_built`: a non-`nil` cache built for the spend meets
    `Sig.ownHashCache`.
  * `ownTxSigHashes_of_body`, `ownTxSigHashes_nonnull`, `outOf_map`,
    `outOf_inputs`: the cache depends on the transaction only through its
    body; a built cache is not `nil`; the view's coins under `outOf`.
  * `hashCacheEntry_of_built`, `ownHashCache_of_entry`: the two ends of the
    entry invariant, above.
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


/-! ### Entries of a `HashCache` -/

/-- The view's coins agree with a global assignment `outOf` of outputs to
outpoints: every coin the view holds carries the output `outOf` names. -/
def ViewAgrees (outOf : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) : Prop :=
  ∀ op c, view op = some c → outOf op = some c.output

/-- **A `HashCache` entry** under the key `k`: a cache built
(`ownTxSigHashes`) for some transaction whose body has txid `k`, with the
outputs `outOf` names for its inputs. -/
def hashCacheEntry {K : Type} (txid : _root_.BtcLean.TxBody → K)
    (outOf : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut) (k : K) (sh : Loc) :
    IProp GF :=
  iprop(∃ (tx' : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut),
    ⌜txid tx'.body = k ∧
      tx'.body.inputs.val.map (fun inp => outOf inp.prevout) = spent.map some⌝ ∗
    ownTxSigHashes sh tx' spent)

/-- The cache depends on the transaction only through its body. -/
theorem ownTxSigHashes_of_body (sh : Loc) {tx tx' : _root_.BtcLean.Tx}
    (spent : List _root_.BtcLean.TxOut) (h : tx'.body = tx.body) :
    ownTxSigHashes (GF := GF) sh tx' spent ⊢ ownTxSigHashes sh tx spent := by
  unfold ownTxSigHashes
  rw [h]

/-- A built cache is not `nil`. -/
theorem ownTxSigHashes_nonnull (sh : Loc) (tx : _root_.BtcLean.Tx)
    (spent : List _root_.BtcLean.TxOut) :
    ownTxSigHashes (GF := GF) sh tx spent ⊢ ⌜sh ≠ null⌝ := by
  unfold ownTxSigHashes
  iintro ⟨%h, -⟩
  ipureintro; exact h

theorem outOf_map {outOf : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin} (hagree : ViewAgrees outOf view)
    (ins : List _root_.BtcLean.TxIn) (coins : List _root_.BtcLean.Coin)
    (h : ins.map (fun inp => view inp.prevout) = coins.map some) :
    ins.map (fun inp => outOf inp.prevout) =
      (coins.map _root_.BtcLean.Coin.output).map some := by
  induction ins generalizing coins with
  | nil =>
    cases coins with
    | nil => rfl
    | cons _ _ => simp at h
  | cons inp rest ih =>
    cases coins with
    | nil => simp at h
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨hagree _ _ h.1, ih cs h.2⟩

theorem outOf_inputs {outOf : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut}
    {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin} {tx : _root_.BtcLean.Tx}
    {coins : List _root_.BtcLean.Coin} (hagree : ViewAgrees outOf view)
    (hcoins : CoinsOfView view tx coins) :
    tx.body.inputs.val.map (fun inp => outOf inp.prevout) =
      (coins.map _root_.BtcLean.Coin.output).map some :=
  outOf_map hagree _ coins hcoins

/-- **What `AddSigHashes` stores is an entry** (module header): the cache
`NewTxSigHashes(tx, view)` builds (`wpNewTxSigHashes_view`), for a view whose
coins agree with `outOf`, is an entry under the transaction's txid. -/
theorem hashCacheEntry_of_built {K : Type} (txid : _root_.BtcLean.TxBody → K)
    (outOf : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx)
    (coins : List _root_.BtcLean.Coin) (sh : Loc) (hagree : ViewAgrees outOf view)
    (hcoins : CoinsOfView view tx coins) :
    ownTxSigHashes (GF := GF) sh tx (coins.map _root_.BtcLean.Coin.output) ⊢
      hashCacheEntry txid outOf (txid tx.body) sh := by
  iintro H
  unfold hashCacheEntry
  iexists tx, coins.map _root_.BtcLean.Coin.output
  iframe H
  ipureintro
  exact ⟨rfl, outOf_inputs hagree hcoins⟩

/-- **An entry found under a transaction's txid meets the cache
precondition** (module header): when bodies with equal txids are equal
(`hbind`, a collision-resistance fact about the txid) and the view's coins
agree with `outOf`, the entry under `txid tx.body` meets `Sig.ownHashCache`
for the transaction and the view's coins. -/
theorem ownHashCache_of_entry {K : Type} (txid : _root_.BtcLean.TxBody → K)
    (outOf : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) (tx : _root_.BtcLean.Tx)
    (coins : List _root_.BtcLean.Coin) (sh : Loc)
    (hbind : ∀ b, txid b = txid tx.body → b = tx.body)
    (hagree : ViewAgrees outOf view) (hcoins : CoinsOfView view tx coins) :
    hashCacheEntry (GF := GF) txid outOf (txid tx.body) sh ⊢
      Sig.ownHashCache sh tx (coins.map _root_.BtcLean.Coin.output) := by
  iintro H
  unfold hashCacheEntry
  icases H with ⟨%tx', %spent, %hk, #H⟩
  obtain ⟨hid, hsp⟩ := hk
  have hbody := hbind _ hid
  have hsp' : spent = coins.map _root_.BtcLean.Coin.output := by
    rw [hbody, outOf_inputs hagree hcoins] at hsp
    exact (List.map_injective_iff.2 (Option.some_injective _) hsp).symm
  subst hsp'
  ihave #H2 := ownTxSigHashes_of_body sh (coins.map _root_.BtcLean.Coin.output) hbody $$ H
  ihave %hnn := ownTxSigHashes_nonnull sh tx _ $$ H2
  iapply ownHashCache_of_built sh tx _ hnn $$ H2

end

end
end BlockchainCheck
end Perennial
