import Txscript.Engine.Setup.PrevOuts
import Txscript.Sighash.ShallowCopy

/-!
  # Resolving the previous outputs: `fetchPrevOuts`

  `NewEngine` resolves the outputs a witness spend may read through the
  caller's `PrevOutputFetcher`, an interface value. `fetchPrevOuts(tx,
  fetcher)` returns `nil` for a `nil` fetcher; otherwise a fresh slice whose
  entry `i` is `fetcher.FetchPrevOutput(tx.TxIn[i].PreviousOutPoint)`.

  The fetcher is caller code, so its behaviour is a stated hypothesis,
  `FetcherSpec ii lookup` (persistent): on a Go outpoint representing the
  Lean outpoint `op`, `FetchPrevOutput` returns a pointer that is `nil` when
  `lookup op = none` and otherwise is a non-`nil` pointer to a represented
  output `out` with `lookup op = some out` (`fetchedEntry`).

  `wpFetchPrevOuts` proves that the result holds, read-only, one fetched
  entry per input, in input order, `nil` exactly where the lookup is `none`
  (`ownFetched`). `fetched_ownPrevOuts` turns that into the `ownPrevOuts`
  form the sighash triples read, and `fetched_resolved` relates it to the
  `prevOutsResolved` Boolean: it holds exactly when the lookups are
  `allPrevOuts` of one output per input.

  Snapshot bodies unfolded: `fetchPrevOuts` (`Hashcache.lean`).

  Checked claims:
  * `wpFetchPrevOutput`: `FetcherSpec` as a triple.
  * `wpFetchPrevOuts`: for a non-`nil` fetcher meeting `FetcherSpec`, the
    result holds one fetched entry per input, `nil` exactly where unresolved.
  * `wpFetchPrevOuts_nil`: for the `nil` fetcher the result is `nil`.
  * `fetched_ownPrevOuts`: fetched entries are previous-output entries.
  * `fetched_resolved`: the `prevOutsResolved` Boolean of fetched entries
    holds exactly when they are `allPrevOuts` of one output per input.
  * `fetchedEntry_nil_iff`, `fetchedEntry_prevOutEntry`: a fetched entry is
    `nil` exactly when unresolved, and is a previous-output entry.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions]

/-- A pointer the fetcher returned for an outpoint whose lookup is `o`: `nil`
for `none`, a non-`nil` pointer to the represented output for `some`. -/
def fetchedEntry (p : Loc) : Option _root_.BtcVerified.TxOut → IProp GF
  | none => iprop(⌜p = null⌝)
  | some out => iprop(⌜p ≠ null⌝ ∗ ownTxOut p out)

instance fetchedEntry_persistent (p : Loc) (o : Option _root_.BtcVerified.TxOut) :
    Persistent (fetchedEntry (GF := GF) p o) := by
  cases o <;> unfold fetchedEntry <;> infer_instance

/-- **The fetcher contract** (module header): `FetchPrevOutput`, called on a
Go outpoint representing `op`, returns a pointer that is the fetched entry of
`lookup op`. -/
def FetcherSpec (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut) : IProp GF :=
  iprop(□ ∀ (v : wire.v2.OutPoint) (op : _root_.BtcVerified.OutPoint) (Φ : val → IProp GF),
    ⌜OutPointRel v op⌝ -∗ ▷ (∀ p : Loc, fetchedEntry p (lookup op) -∗ Φ #p) -∗
    WP (App (Val #(methods ii.ty go!"FetchPrevOutput" ii.v)) (Val #v)) {{ Φ }})

instance fetcherSpec_persistent (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut) :
    Persistent (FetcherSpec (GF := GF) ii lookup) := by
  unfold FetcherSpec; infer_instance

/-- `FetcherSpec` as a triple: on a Go outpoint representing `op`,
`FetchPrevOutput` returns the fetched entry of `lookup op`. -/
theorem wpFetchPrevOutput (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (v : wire.v2.OutPoint) (op : _root_.BtcVerified.OutPoint) (h : OutPointRel v op) :
    {{ (FetcherSpec ii lookup : IProp GF) }}
      (App (Val #(methods ii.ty go!"FetchPrevOutput" ii.v)) (Val #v))
    {{ (p : Loc), RET #p; fetchedEntry p (lookup op) }} := by
  iintro %Φ #Hf HΦ
  unfold FetcherSpec
  iapply Hf $$ %v %op %Φ %h
  inext
  iintro %p Hp
  iapply HΦ $$ Hp

/-- The lookups of a transaction's inputs, in input order. -/
def inputLookups (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (tx : _root_.BtcVerified.Tx) : List (Option _root_.BtcVerified.TxOut) :=
  tx.body.inputs.val.map fun inp => lookup inp.prevout

/-- A fetched entry is `nil` exactly when its lookup is `none`. -/
theorem fetchedEntry_nil_iff (p : Loc) (o : Option _root_.BtcVerified.TxOut) :
    fetchedEntry (GF := GF) p o ⊢ ⌜p = null ↔ o = none⌝ := by
  cases o with
  | none => unfold fetchedEntry; iintro %h; ipureintro; simp [h]
  | some out => unfold fetchedEntry; iintro ⟨%h, -⟩; ipureintro; simp [h]

/-- Pointers `ps` are `nil` exactly at the `none` entries of `outs`. -/
def NilExactlyAtNone (ps : List Loc) (outs : List (Option _root_.BtcVerified.TxOut)) : Prop :=
  ∀ (i : Nat) p o, ps[i]? = some p → outs[i]? = some o → (p = null ↔ o = none)

/-- The slice `sl` holds, read-only, one fetched entry per element of
`outs`, `nil` exactly at the `none` elements. -/
def ownFetched (sl : GoSlice) (outs : List (Option _root_.BtcVerified.TxOut)) : IProp GF :=
  iprop(∃ ps : List Loc, sl ↦*□ ps ∗ ⌜ps.length = outs.length ∧ NilExactlyAtNone ps outs⌝ ∗
    [∗list] x ∈ ps.zip outs, fetchedEntry x.1 x.2)

/-- For a represented transaction and a non-`nil` fetcher meeting
`FetcherSpec`, `fetchPrevOuts` returns a slice holding one fetched entry per
input, in input order. -/
theorem wpFetchPrevOuts
    [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl]
    (m : Loc) (tx : _root_.BtcVerified.Tx) (ii : GoInterfaceOk)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut) :
    {{ (ownMsgTx m tx ∗ FetcherSpec ii lookup : IProp GF) }}
      (App (App (Val #(functions txscript.v2.fetchPrevOuts [])) (Val #m))
        (Val #(interface.ok ii)))
    {{ (sl : GoSlice), RET #sl; ownFetched sl (inputLookups lookup tx) }} := by
  wp_start as ⟨#Htx, #Hf⟩
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  wp_auto
  wp_apply (wp_slice_make2 (V := Loc) v.TxIn'.len) $$ [] as %sl ⟨Hsl, Hcap⟩
  · ipureintro; exact Hlen.2
  rename_i _ ki_ptr
  irename : (ki_ptr ↦ zero_val w64 : IProp GF) => ki
  have hlk : (inputLookups lookup tx).length = ins.length := by
    simp [inputLookups, Hrel.2.2.1]
  ihave HI : iprop(∃ (n : w64) (cur : Loc) (k : w64) (ps : List Loc),
      "i" ∷ i_ptr ↦ n ∗ "txIn" ∷ txIn_ptr ↦ cur ∗ "ki" ∷ ki_ptr ↦ k ∗
      "Hsl" ∷ sl ↦* (ps ++ List.replicate (ins.length - ps.length) (zero_val Loc)) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len ∧ ps.length = (sint.Z n).toNat ∧
        NilExactlyAtNone ps (inputLookups lookup tx)⌝ ∗
      "#Hps" ∷ [∗list] x ∈ ps.zip (inputLookups lookup tx), fetchedEntry x.1 x.2) $$ [i txIn ki Hsl]
  · iexists _, _, _, []
    rw [← Hlen.1]
    iframe
    isplitr
    · ipureintro; refine ⟨by word, by word, by simp, fun i p o h => by simp at h⟩
    · simp only [List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; itrivial
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < tx.body.inputs.val.length := by omega
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z n).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [BtcVerified.Tx.length_witnesses]; exact hk')⟩
    ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
      (i := (sint.Z n).toNat) (x := (p, inp, w))
      (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
    unfold ownTxIn
    icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
    ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    wp_apply (wpFetchPrevOutput ii lookup vi.PreviousOutPoint' inp.prevout Hvi.1) $$ [] as %q #Hq
    · iexact Hf
    ihave %Hsllen := ownSlice_len $$ Hsl
    have hpsle : ps.length ≤ ins.length := by omega
    simp only [List.length_append, List.length_replicate] at Hsllen
    have hslz : sint.Z sl.len = sint.Z v.TxIn'.len := by
      have e1 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
      have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
      omega
    rw [ite_eq_left ⟨Hn.1, by omega⟩]
    wp_apply (wp_store_slice_index sl (sint.Z n) _ q) $$ [Hsl] as Hsl
    · iframe; ipureintro; simp only [List.length_append, List.length_replicate]; omega
    wp_for_post
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    have hsucc : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by rw [advance]; omega
    iexists _, _, _, ps ++ [q]
    have hset : (ps ++ List.replicate (ins.length - ps.length) (zero_val Loc)).set
        (sint.Z n).toNat q =
        (ps ++ [q]) ++ List.replicate (ins.length - (ps ++ [q]).length) (zero_val Loc) := by
      have hL : ins.length - ps.length = (ins.length - (ps.length + 1)) + 1 := by omega
      rw [hL, List.replicate_succ, ← Hn.2.2.1]
      simp
    rw [hset]
    ihave %Hqn := fetchedEntry_nil_iff q _ $$ Hq
    have hlq : (inputLookups lookup tx)[ps.length]? = some (lookup inp.prevout) := by
      simp [inputLookups, Hn.2.2.1, hinp]
    iframe
    isplitr
    · ipureintro
      refine ⟨by word, by word, by rw [hsucc]; simp [Hn.2.2.1], ?_⟩
      intro i r o hr ho
      by_cases hi : i < ps.length
      · rw [List.getElem?_append_left hi] at hr
        exact Hn.2.2.2 i r o hr ho
      · have hle : ps.length ≤ i := by omega
        rw [List.getElem?_append_right hle] at hr
        obtain rfl : i = ps.length := by
          by_contra hne
          have : 0 < i - ps.length := by omega
          simp [List.getElem?_eq_none (by simp; omega : [q].length ≤ i - ps.length)] at hr
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hr
        rw [hlq, Option.some.injEq] at ho
        subst hr ho; exact Hqn
    · iapply bigSepL_zip_snoc (fun p o => fetchedEntry (GF := GF) p o) ps _ q _ ?_ $$ Hps Hq
      exact hlq
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    have hend : ps.length = ins.length := by
      have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
      omega
    rw [hend, Nat.sub_self, List.replicate_zero, List.append_nil]
    imod ownSlice_persist sl (DFrac.own 1) ps $$ Hsl with #Hsl
    wp_auto
    iapply HΦ
    unfold ownFetched
    iexists ps
    iframe Hsl Hps
    ipureintro
    exact ⟨by rw [hend, hlk], Hn.2.2.2⟩

/-- For the `nil` fetcher, `fetchPrevOuts` returns the `nil` slice. -/
theorem wpFetchPrevOuts_nil
    [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl] (m : Loc) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions txscript.v2.fetchPrevOuts [])) (Val #m))
        (Val #interface.nil))
    {{ RET #slice.nil; True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

/-- A fetched entry is a previous-output entry. -/
theorem fetchedEntry_prevOutEntry (p : Loc) (o : Option _root_.BtcVerified.TxOut) :
    fetchedEntry (GF := GF) p o ⊢ prevOutEntry p o := by
  cases o with
  | none => unfold fetchedEntry prevOutEntry; iintro -; itrivial
  | some out => unfold fetchedEntry prevOutEntry; iintro ⟨-, H⟩; iexact H

/-- Fetched entries are previous-output entries (`ownPrevOuts`). -/
theorem fetched_ownPrevOuts (sl : GoSlice) (outs : List (Option _root_.BtcVerified.TxOut)) :
    ownFetched (GF := GF) sl outs ⊢ ownPrevOuts sl outs := by
  unfold ownFetched ownPrevOuts
  iintro ⟨%ps, #Hsl, %Hl, #H⟩
  iexists ps
  iframe Hsl
  isplitr
  · ipureintro; exact Hl.1
  ihave #H' := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  iapply fetchedEntry_prevOutEntry
  iapply H' $$ %k %x %hx

/-- Fetched entries are all resolved, one per input, exactly when the
entries are `allPrevOuts` of a list of outputs with one output per input. -/
theorem fetched_resolved (n : Nat) (ps : List Loc) (outs : List (Option _root_.BtcVerified.TxOut))
    (hlen : ps.length = outs.length) (hnil : NilExactlyAtNone ps outs) :
    resolvedB n ps = true ↔
      ∃ spent : List _root_.BtcVerified.TxOut, spent.length = n ∧ outs = allPrevOuts spent :=
  resolved_iff_allPrevOuts n ps outs hlen hnil

end

end
end Setup
end TxscriptEngine
end Perennial
