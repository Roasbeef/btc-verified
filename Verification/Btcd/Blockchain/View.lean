import Blockchain.Struct
import Txscript.Engine.Setup.NewEngineFullRule
import Txscript.Engine.Setup.NewEngineFullFrame
import BtcLean.Chainstate.Coin

/-!
  # The utxo view as a previous-output fetcher

  btcd's `UtxoViewpoint` (fork `blockchain/utxoviewpoint.go`) holds the coins
  a block or transaction spends in a Go map from outpoint to entry pointer:

  ```go
  type UtxoViewpoint struct { entries map[wire.OutPoint]*UtxoEntry; bestHash chainhash.Hash }
  func (view *UtxoViewpoint) LookupEntry(outpoint wire.OutPoint) *UtxoEntry {
      return view.entries[outpoint]
  }
  func (view *UtxoViewpoint) FetchPrevOutput(op wire.OutPoint) *wire.TxOut {
      prevOut := view.entries[op]
      if prevOut == nil { return nil }
      return &wire.TxOut{Value: prevOut.amount, PkScript: prevOut.PkScript()}
  }
  ```

  `ownUtxoView vp view` says the view at `vp` represents the abstract view
  `view : OutPoint → Option Coin`, read-only: the `entries` map points-to (at
  the discarded fraction) holds a Go map `gm`, and for every Go outpoint `k`
  representing the Lean outpoint `op` (`OutPointRel`), the entry pointer
  `gm` gives for `k` (`nil` when absent) is `nil` when `view op = none`, and
  otherwise points to an entry whose `amount` has the bit pattern of the
  coin's value and whose `pkScript` holds the coin's script (`entryRep`).
  The coin's provenance (height, coinbase flag) is not related: the script
  check does not read it.

  ## The outpoint key contract

  A Go map lookup compares keys with `==`. Perennial's model of a map
  (`Perennial/Golang/Theory/Map.lean`) needs, of the key type, that `==` is
  equality of values and that the value encoding is injective. For
  `wire.OutPoint` (a struct of a `[32]byte` array and a `uint32`) Perennial
  at the pinned revision gives neither: it has no rule for `==` on array
  values, and its value encoding of a translated struct is abstract.
  `OutPointKeyContract` states both for `wire.OutPoint`; Go's specification
  makes `==` on arrays and structs field-wise equality, so on outpoints it is
  equality of values. This is the only assumption of this file beyond the
  snapshot's type facts.

  Checked claims:
  * `wpLookupEntry`: `view.LookupEntry(k)`, for `k` representing `op`,
    returns a pointer that is the entry of `view op` (`entryRep`).
  * `wpUtxoViewFetchPrevOutput`: `view.FetchPrevOutput(k)` returns the
    fetched entry (`Setup.fetchedEntry`) of `viewLookup view op`: `nil` when
    the view has no coin, else a fresh `*wire.TxOut` representing the coin's
    output.
  * `fetcherSpec_utxoView`: the view, converted to `txscript.PrevOutputFetcher`,
    meets the fetcher contract `Setup.FetcherSpec` with `viewLookup view`.
  * `fetcherAgrees_of_coins`, `allResolve_of_coins`, `coin_of_coins`:
    when the coins are the view's coins of the inputs, in input order, the
    view's lookup agrees with their outputs (`Setup.FetcherAgrees`), every
    input resolves (`Setup.AllResolve`), and input `i`'s coin is `coins[i]`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash TxscriptCrypto TxscriptEngine

namespace BlockchainCheck
noncomputable section

/-- Decidable equality of Go outpoint values, classically: the map model
indexes its abstract maps by a type with decidable equality. -/
noncomputable instance instDecidableEqOutPoint [GooseExts] : DecidableEq wire.v2.OutPoint :=
  Classical.decEq _

/-- The output the view's coin at `op` carries, if any. -/
def viewLookup (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (op : _root_.BtcLean.OutPoint) : Option _root_.BtcLean.TxOut :=
  (view op).map _root_.BtcLean.Coin.output

/-- The coins are the view's coins of the transaction's inputs, one per
input in input order: the view holds a coin for every input. -/
def CoinsOfView (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (tx : _root_.BtcLean.Tx) (coins : List _root_.BtcLean.Coin) : Prop :=
  tx.body.inputs.val.map (fun inp => view inp.prevout) = coins.map some

/-- With the coins the view's coins of the inputs, there is one coin per
input. -/
theorem length_of_coins {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin}
    {tx : _root_.BtcLean.Tx} {coins : List _root_.BtcLean.Coin}
    (h : CoinsOfView view tx coins) : coins.length = tx.body.inputs.val.length := by
  have := congrArg List.length h
  simpa using this.symm

/-- With the coins the view's coins of the inputs, input `i`'s outpoint has
the coin `coins[i]` in the view. -/
theorem coin_of_coins {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin}
    {tx : _root_.BtcLean.Tx} {coins : List _root_.BtcLean.Coin}
    (h : CoinsOfView view tx coins) {i : Nat} {inp : _root_.BtcLean.TxIn}
    (hinp : tx.body.inputs.val[i]? = some inp) : coins[i]?.isSome ∧
      ∀ c, coins[i]? = some c → view inp.prevout = some c := by
  have h1 := congrArg (·[i]?) h
  simp only [List.getElem?_map, hinp, Option.map_some] at h1
  refine ⟨?_, fun c hc => ?_⟩
  · cases hc : coins[i]? with
    | none => rw [hc] at h1; simp at h1
    | some c => simp
  · rw [hc] at h1; simpa using h1

/-- With the coins the view's coins of the inputs, the view's lookup agrees
with the coins' outputs wherever it resolves an input's outpoint. -/
theorem fetcherAgrees_of_coins {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin}
    {tx : _root_.BtcLean.Tx} {coins : List _root_.BtcLean.Coin}
    (h : CoinsOfView view tx coins) :
    Setup.FetcherAgrees (viewLookup view) tx (coins.map _root_.BtcLean.Coin.output) := by
  intro i inp o hinp hlook
  obtain ⟨hs, hc⟩ := coin_of_coins h hinp
  obtain ⟨c, hci⟩ := Option.isSome_iff_exists.mp hs
  have hv := hc c hci
  simp only [viewLookup, hv, Option.map_some, Option.some.injEq] at hlook
  simp [List.getElem?_map, hci, hlook]

/-- With the coins the view's coins of the inputs, every input's outpoint
resolves through the view's lookup. -/
theorem allResolve_of_coins {view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin}
    {tx : _root_.BtcLean.Tx} {coins : List _root_.BtcLean.Coin}
    (h : CoinsOfView view tx coins) : Setup.AllResolve (viewLookup view) tx := by
  intro inp hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hinp : tx.body.inputs.val[i]? = some tx.body.inputs.val[i] :=
    List.getElem?_eq_getElem hi
  obtain ⟨hs, hc⟩ := coin_of_coins h hinp
  obtain ⟨c, hci⟩ := Option.isSome_iff_exists.mp hs
  simp [viewLookup, hc c hci]

/-- **The outpoint key contract** (module header): Go `==` at `wire.OutPoint`
is equality of values, and the value encoding of outpoints is injective. -/
class OutPointKeyContract [GooseExts] [GoGlobalContext] [GoLocalContext] : Prop where
  /-- Distinct outpoints are distinct values. -/
  intoVal_inj : go.IntoValInj wire.v2.OutPoint
  /-- `k == k'` at `wire.OutPoint` is `k = k'`. -/
  go_eq : ∀ k k' : wire.v2.OutPoint,
    ⟦GoOp GoEquals wire.v2.OutPoint.ty, (#k, #k')⟧ ⤳ #(decide (k = k'))

attribute [instance] OutPointKeyContract.intoVal_inj OutPointKeyContract.go_eq

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [blockchain.UtxoViewpointFacts] [blockchain.txoFlags.TypeAssumptions]
variable [blockchain.UtxoEntry.TypeAssumptions]


/-- The pointer `p` is the view entry of `o`: `nil` for `none`; for a coin, a
non-`nil` pointer to an entry, read-only, whose amount has the bit pattern of
the coin's value and whose script slice holds the coin's script. -/
def entryRep (p : Loc) : Option _root_.BtcLean.Coin → IProp GF
  | none => iprop(⌜p = null⌝)
  | some c => iprop(⌜p ≠ null⌝ ∗ ∃ e : blockchain.UtxoEntry, p ↦□ e ∗
      e.pkScript' ↦*□ ofU8 c.output.scriptPubKey.code.val ∗
      ⌜e.amount' = c.output.value.toBitVec⌝)

instance entryRep_persistent (p : Loc) (o : Option _root_.BtcLean.Coin) :
    Persistent (entryRep (GF := GF) p o) := by
  cases o <;> unfold entryRep <;> infer_instance

/-- **The view representation** (module header): the view at `vp` holds the
coins `view`, read-only. -/
def ownUtxoView [OutPointKeyContract] (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) : IProp GF :=
  iprop(∃ (v : blockchain.UtxoViewpoint) (gm : GMap wire.v2.OutPoint Loc),
    vp ↦□ v ∗ ownMap (GF := GF) v.entries' DFrac.discard gm ∗
    □ ∀ (k : wire.v2.OutPoint) (op : _root_.BtcLean.OutPoint), ⌜OutPointRel k op⌝ -∗
      entryRep ((gm !! k).getD null) (view op))

instance ownUtxoView_persistent [OutPointKeyContract] (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) :
    Persistent (ownUtxoView (GF := GF) vp view) := by
  unfold ownUtxoView; infer_instance

omit [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
  [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions]
  [txscript.v2.PrevOutputFetcher.TypeAssumptions] [blockchain.UtxoViewpointFacts] in
/-- `entry.PkScript()` returns the entry's `pkScript` field. -/
theorem wpUtxoEntryPkScript (q : Loc) (s : GoSlice) :
    {{ (structFieldRef blockchain.UtxoEntry go!"pkScript" q ↦□ s : IProp GF) }}
      (App (Val (q @!! go.GoType.PointerType blockchain.UtxoEntry.ty @!! go!"PkScript"))
        (Val #()))
    {{ RET #s; True }} := by
  wp_start as #Hs
  wp_auto
  iapply HΦ; itrivial

omit [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
  [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions]
  [txscript.v2.PrevOutputFetcher.TypeAssumptions] [blockchain.UtxoViewpointFacts] in
/-- `entry.Amount()` returns the entry's `amount` field. -/
theorem wpUtxoEntryAmount (q : Loc) (a : w64) :
    {{ (structFieldRef blockchain.UtxoEntry go!"amount" q ↦□ a : IProp GF) }}
      (App (Val (q @!! go.GoType.PointerType blockchain.UtxoEntry.ty @!! go!"Amount"))
        (Val #()))
    {{ RET #a; True }} := by
  wp_start as #Hs
  wp_auto
  iapply HΦ; itrivial

omit [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions] in
/-- `view.LookupEntry(k)`, for a Go outpoint `k` representing `op`, returns a
pointer that is the view entry of `view op`. -/
theorem wpLookupEntry [OutPointKeyContract] (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (k : wire.v2.OutPoint) (op : _root_.BtcLean.OutPoint) (h : OutPointRel k op) :
    {{ (ownUtxoView vp view : IProp GF) }}
      (App (Val (vp @!! go.GoType.PointerType blockchain.UtxoViewpoint.ty @!! go!"LookupEntry"))
        (Val #k))
    {{ (p : Loc), RET #p; entryRep p (view op) }} := by
  wp_start as #Hv
  unfold ownUtxoView
  icases Hv with ⟨%v, %gm, #Hvp, #Hmap, #Hrep⟩
  ihave ⟨#He, #Hb⟩ := UtxoViewpoint_fields vp v _ $$ Hvp
  wp_auto
  wp_apply (wp_map_lookup1 _ _ v.entries' gm k DFrac.discard) $$ [Hmap] as -
  · iexact Hmap
  iapply HΦ
  iapply Hrep $$ %k %op %h

omit [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions] in
/-- `view.FetchPrevOutput(k)`, for a Go outpoint `k` representing `op`,
returns the fetched entry of the view's output at `op`: `nil` when the view
has no coin there, else a fresh `*wire.TxOut` representing the coin's
output. -/
theorem wpUtxoViewFetchPrevOutput [OutPointKeyContract] (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (k : wire.v2.OutPoint) (op : _root_.BtcLean.OutPoint) (h : OutPointRel k op) :
    {{ (ownUtxoView vp view : IProp GF) }}
      (App (Val (vp @!! go.GoType.PointerType blockchain.UtxoViewpoint.ty @!!
        go!"FetchPrevOutput")) (Val #k))
    {{ (p : Loc), RET #p; Setup.fetchedEntry p (viewLookup view op) }} := by
  wp_start as #Hv
  unfold ownUtxoView
  icases Hv with ⟨%v, %gm, #Hvp, #Hmap, #Hrep⟩
  ihave ⟨#He, #Hb⟩ := UtxoViewpoint_fields vp v _ $$ Hvp
  wp_auto
  wp_apply (wp_map_lookup1 _ _ v.entries' gm k DFrac.discard) $$ [Hmap] as -
  · iexact Hmap
  ihave #Hent := Hrep $$ %k %op %h
  generalize (gm !! k).getD (zero_val Loc) = q
  cases hc : view op with
  | none =>
    unfold entryRep
    icases Hent with %hq
    subst hq
    wp_auto
    iapply HΦ
    simp only [viewLookup, hc, Option.map_none]
    unfold Setup.fetchedEntry
    ipureintro; rfl
  | some c =>
    unfold entryRep
    icases Hent with ⟨%hq, %e, #Hq, #Hs, %Ha⟩
    ihave ⟨#Fa, #Fs, #Fh, #Ff⟩ := UtxoEntry_fields q e _ $$ Hq
    rw [decide_eq_false hq]
    iapply wp_fupd
    wp_auto
    wp_apply (wpUtxoEntryPkScript q e.pkScript') $$ []
    · iexact Fs
    icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨Hr, %Hrnn⟩
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ Hr with #Hr
    imodintro
    iapply HΦ
    simp only [viewLookup, hc, Option.map_some]
    unfold Setup.fetchedEntry ownTxOut txOutAt
    isplitr
    · ipureintro; exact Hrnn
    iexists { Value' := e.amount', PkScript' := e.pkScript' }
    isplitr
    · iexact Hr
    isplitr
    · iexact Hs
    ipureintro; exact Ha

omit [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.MsgTx.TypeAssumptions] in
/-- The view at `vp`, as a `txscript.PrevOutputFetcher` (the interface value
holding the `*UtxoViewpoint`), meets the fetcher contract with the view's
lookup: `FetchPrevOutput` on an outpoint representing `op` returns the
fetched entry of the view's output at `op`. -/
theorem fetcherSpec_utxoView [OutPointKeyContract] (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) :
    ownUtxoView (GF := GF) vp view ⊢
      Setup.FetcherSpec ⟨go.GoType.PointerType blockchain.UtxoViewpoint.ty, #vp⟩
        (viewLookup view) := by
  iintro #Hv
  unfold Setup.FetcherSpec
  imodintro
  iintro %k %op %Φ %h HΦ
  iapply (wpUtxoViewFetchPrevOutput vp view k op h) $$ Hv HΦ

end

end
end BlockchainCheck
end Perennial
