import Txscript.Engine.Setup.Fetch

/-!
  # Resolving one previous output: `fetchInputPrevOut`

  When the caller supplies a hash cache, `NewEngine` resolves only the
  previous output of the input being verified: `fetchInputPrevOut(tx, idx,
  fetcher)` returns `nil` for a `nil` fetcher or an index naming no input, and
  otherwise a fresh slice with one entry per input, all `nil` except entry
  `idx`, which is `fetcher.FetchPrevOutput(tx.TxIn[idx].PreviousOutPoint)`.

  `onlyLookup n k o` is the Lean list of lookups this represents: `n`
  unresolved entries with entry `k` replaced by `o`.

  Snapshot bodies unfolded: `fetchInputPrevOut` (`Hashcache.lean`).

  Checked claims:
  * `wpFetchInputPrevOut`: for a valid index and a non-`nil` fetcher meeting
    `FetcherSpec`, the result holds, read-only, the fetched entries
    `onlyLookup` of the input's lookup (`ownFetched`).
  * `wpFetchInputPrevOut_nil`: for the `nil` fetcher the result is `nil`.
  * `onlyLookup_length`, `onlyLookup_getElem?_self`: the list has one entry
    per input, and entry `k` is the lookup.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash

namespace TxscriptEngine
namespace Setup
noncomputable section

/-- `n` unresolved previous-output entries, with entry `k` replaced by `o`. -/
def onlyLookup (n k : Nat) (o : Option _root_.BtcVerified.TxOut) :
    List (Option _root_.BtcVerified.TxOut) :=
  (List.replicate n none).set k o

/-- `onlyLookup n k o` has `n` entries. -/
theorem onlyLookup_length (n k : Nat) (o : Option _root_.BtcVerified.TxOut) :
    (onlyLookup n k o).length = n := by
  simp [onlyLookup]

/-- For `k < n`, entry `k` of `onlyLookup n k o` is `o`. -/
theorem onlyLookup_getElem?_self {n k : Nat} (h : k < n) (o : Option _root_.BtcVerified.TxOut) :
    (onlyLookup n k o)[k]? = some o := by
  simp [onlyLookup, h]

section
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The call `fetchInputPrevOut(tx, idx, fetcher)`. -/
noncomputable abbrev fetchInputPrevOutCall (m : Loc) (idx : w64) (fetcher : GoInterface) : Expr :=
  App (App (App (Val #(functions txscript.v2.fetchInputPrevOut [])) (Val #m)) (Val #idx))
    (Val #fetcher)

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [FuncUnfold txscript.v2.fetchInputPrevOut [] txscript.v2.fetchInputPrevOut.impl]

/-- For a represented transaction, an index naming its input `inp`, and a
non-`nil` fetcher meeting `FetcherSpec`, `fetchInputPrevOut` returns a slice
holding the fetched entries `onlyLookup` of `lookup inp.prevout` at the
index. -/
theorem wpFetchInputPrevOut (m : Loc) (tx : _root_.BtcVerified.Tx) (idx : w64)
    (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (inp : _root_.BtcVerified.TxIn) (hpos : 0 ≤ sint.Z idx)
    (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp) :
    {{ (ownMsgTx m tx ∗ FetcherSpec ii lookup : IProp GF) }}
      (fetchInputPrevOutCall m idx (interface.ok ii))
    {{ (sl : GoSlice), RET #sl;
        ownFetched sl (onlyLookup tx.body.inputs.val.length (sint.Z idx).toNat
          (lookup inp.prevout)) }} := by
  unfold fetchInputPrevOutCall
  wp_start as ⟨#Htx, #Hf⟩
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.mp hinp
  have hk : (sint.Z idx).toNat < ins.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [BtcVerified.Tx.length_witnesses]; exact hk')⟩
  ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := (sint.Z idx).toNat) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold ownTxIn
  icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
  ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
  have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
  have hlt : sint.Z idx < sint.Z v.TxIn'.len := by omega
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_auto
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; omega
  wp_apply (wp_slice_make2 (V := Loc) v.TxIn'.len) $$ [] as %sl ⟨Hsl, Hcap⟩
  · ipureintro; exact Hlen.2
  rw [ite_eq_left ⟨hpos, hlt⟩]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
  · iframe Hins; ipureintro; exact hp
  wp_apply (wpFetchPrevOutput ii lookup vi.PreviousOutPoint' inp.prevout Hvi.1) $$ [] as %q #Hq
  · iexact Hf
  ihave %Hsllen := ownSlice_len $$ Hsl
  simp only [List.length_replicate] at Hsllen
  have hslz : sint.Z idx < sint.Z sl.len := by
    have e1 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
    omega
  rw [ite_eq_left ⟨hpos, hslz⟩]
  wp_apply (wp_store_slice_index sl (sint.Z idx) _ q) $$ [Hsl] as Hsl
  · iframe; ipureintro; simp only [List.length_replicate]; omega
  imod ownSlice_persist sl (DFrac.own 1) _ $$ Hsl with #Hsl
  wp_auto
  iapply HΦ
  ihave %Hqn := fetchedEntry_nil_iff q _ $$ Hq
  unfold ownFetched
  iexists _
  iframe Hsl
  have hn : (sint.nat v.TxIn'.len) = tx.body.inputs.val.length := by omega
  rw [hn]
  isplitr
  · ipureintro
    refine ⟨by simp [onlyLookup], ?_⟩
    intro i r o hr ho
    simp only [onlyLookup] at ho
    rw [List.getElem?_set] at hr ho
    by_cases hi : (sint.Z idx).toNat = i
    · subst hi
      simp only [ite_true, List.length_replicate, hk', Option.some.injEq] at hr ho
      subst hr ho
      exact Hqn
    · simp only [hi, ite_false, List.getElem?_replicate] at hr ho
      split_ifs at hr ho
      · simp only [Option.some.injEq] at hr ho
        subst hr ho
        exact ⟨fun _ => rfl, fun _ => rfl⟩
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %hx
    obtain ⟨y, z⟩ := x
    obtain ⟨hy, hz⟩ := List.getElem?_zip_eq_some.mp hx
    simp only [onlyLookup] at hy hz ⊢
    rw [List.getElem?_set] at hy hz
    by_cases hi : (sint.Z idx).toNat = k
    · subst hi
      simp only [ite_true, List.length_replicate, hk', Option.some.injEq] at hy hz
      subst hy hz
      iexact Hq
    · simp only [hi, ite_false, List.getElem?_replicate] at hy hz
      split_ifs at hy hz
      · simp only [Option.some.injEq] at hy hz
        subst hy hz
        unfold fetchedEntry
        ipureintro
        rfl

/-- For the `nil` fetcher, `fetchInputPrevOut` returns the `nil` slice. -/
theorem wpFetchInputPrevOut_nil (m : Loc) (idx : w64) :
    {{ (True : IProp GF) }}
      (fetchInputPrevOutCall m idx interface.nil)
    {{ RET #slice.nil; True }} := by
  unfold fetchInputPrevOutCall
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

end

end
end Setup
end TxscriptEngine
end Perennial
