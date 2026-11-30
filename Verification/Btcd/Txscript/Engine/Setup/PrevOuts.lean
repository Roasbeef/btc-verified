import Txscript.Sighash.Hashcache

/-!
  # Resolving the previous outputs: `prevOutsResolved`

  `NewEngine` builds the hash cache itself only when `prevOutsResolved(tx,
  prevOuts)` holds: the slice has one entry per input and no entry is `nil`.
  `wpPrevOutsResolved` proves the translated function returns exactly that
  Boolean, for a represented transaction and a read-only slice of pointers.
  `prevOutsResolved_iff` restates it for a slice holding previous-output
  entries (`ownPrevOuts`): when every resolved entry points at a represented
  output (which is never `nil`) and every unresolved entry is `nil`, the
  function returns whether every entry is resolved and there is one per
  input.

  Snapshot bodies unfolded: `prevOutsResolved` (`Hashcache.lean`).

  Checked claims:
  * `wpPrevOutsResolved`: `prevOutsResolved` returns whether the slice has
    one entry per input of the represented transaction and no entry is
    `nil`.
  * `resolved_iff_allPrevOuts`: for entries that are `nil` exactly where
    unresolved, that Boolean holds exactly when the entries are
    `allPrevOuts` of some list of outputs with one output per input.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash

namespace TxscriptEngine
namespace Setup

/-- The Boolean `prevOutsResolved` computes, for `n` inputs and the slice's
pointers `ps`: one pointer per input, none `nil`. -/
def resolvedB (n : Nat) (ps : List Loc) : Bool :=
  decide (ps.length = n) && ps.all fun p => decide (p ≠ null)

/-- Non-`nil` pointers that are `nil` exactly at the unresolved entries leave
every entry resolved. -/
theorem exists_map_some_of_all (ps : List Loc) (outs : List (Option _root_.BtcVerified.TxOut))
    (hlen : ps.length = outs.length)
    (hnil : ∀ (i : Nat) p o, ps[i]? = some p → outs[i]? = some o → (p = null ↔ o = none))
    (hall : ∀ p ∈ ps, p ≠ null) :
    ∃ spent : List _root_.BtcVerified.TxOut, outs = spent.map some := by
  induction ps generalizing outs with
  | nil =>
    cases outs with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases outs with
    | nil => simp at hlen
    | cons o outs =>
      have h0 := (hnil 0 p o rfl rfl).not.mp (hall p (by simp))
      obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp h0
      obtain ⟨spent, hs⟩ := ih outs (by simpa using hlen)
        (fun i q r hq hr => hnil (i + 1) q r (by simpa using hq) (by simpa using hr))
        (fun q hq => hall q (by simp [hq]))
      exact ⟨x :: spent, by simp [hs]⟩

/-- Pointers that are `nil` exactly at the unresolved entries are all
non-`nil`, one per input, exactly when the entries are `allPrevOuts` of a list
of outputs with one output per input. -/
theorem resolved_iff_allPrevOuts (n : Nat) (ps : List Loc)
    (outs : List (Option _root_.BtcVerified.TxOut)) (hlen : ps.length = outs.length)
    (hnil : ∀ (i : Nat) p o, ps[i]? = some p → outs[i]? = some o → (p = null ↔ o = none)) :
    resolvedB n ps = true ↔
      ∃ spent : List _root_.BtcVerified.TxOut, spent.length = n ∧ outs = allPrevOuts spent := by
  unfold resolvedB allPrevOuts
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ne_eq]
  constructor
  · rintro ⟨hn, hall⟩
    obtain ⟨spent, rfl⟩ := exists_map_some_of_all ps outs hlen hnil hall
    exact ⟨spent, by rw [← hn, hlen, List.length_map], rfl⟩
  · rintro ⟨spent, hn, rfl⟩
    refine ⟨by rw [hlen, List.length_map, hn], fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < spent.length := by rw [List.length_map] at hlen; omega
    intro h
    have := (hnil i ps[i] (some spent[i]) (List.getElem?_eq_getElem hi)
      (by simp [hi'])).mp h
    exact Option.some_ne_none _ this

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

/-- For a represented transaction and a read-only slice of pointers `ps`,
`prevOutsResolved` returns whether the slice has one entry per input and no
entry is `nil`. -/
theorem wpPrevOutsResolved
    [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
    (m : Loc) (tx : _root_.BtcVerified.Tx) (sl : GoSlice) (ps : List Loc) :
    {{ (ownMsgTx m tx ∗ sl ↦*□ ps : IProp GF) }}
      (App (App (Val #(functions txscript.v2.prevOutsResolved [])) (Val #m)) (Val #sl))
    {{ RET #(resolvedB tx.body.inputs.val.length ps); True }} := by
  wp_start as ⟨#Htx, #Hps⟩
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hplen := ownSlice_len $$ Hps
  wp_auto
  wp_if_destruct
  · ihave HI : iprop(∃ (n : w64) (cur : Loc),
        "i" ∷ i_ptr ↦ n ∗ "prevOut" ∷ prevOut_ptr ↦ cur ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝ ∗
        "%Hall" ∷ ⌜∀ p ∈ ps.take (sint.Z n).toNat, p ≠ null⌝) $$ [i prevOut]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      simp
    wp_for HI
    by_cases live : sint.Z n < sint.Z sl.len
    · rw [decide_eq_true live]
      simp only [ite_true]
      wp_auto
      have hk : (sint.Z n).toNat < ps.length := by word
      obtain ⟨p, hp⟩ : ∃ p, ps[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
      rw [ite_eq_left ⟨Hn.1, live⟩]
      wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard p Hn.1 $$ [] as -
      · iframe Hps; ipureintro; exact hp
      wp_if_destruct
      · wp_for_post
        have hf : resolvedB tx.body.inputs.val.length ps = false := by
          unfold resolvedB
          have hmem : null ∈ ps := List.mem_of_getElem? hp
          simp only [Bool.and_eq_false_iff, List.all_eq_false]
          exact Or.inr ⟨null, hmem, by simp⟩
        rw [hf]
        iapply HΦ
        itrivial
      · wp_for_post
        iframe
        iexists _, _
        iframe
        have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_⟩
        rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
          List.take_add_one, hp]
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact Hall q hq
        · simp only [Option.toList_some, List.mem_singleton] at hq
          subst hq; assumption
    · rw [decide_eq_false live]
      simp only [Bool.false_eq_true, ite_false]
      wp_auto
      have ht : resolvedB tx.body.inputs.val.length ps = true := by
        unfold resolvedB
        have hend : ps.length ≤ (sint.Z n).toNat := by word
        rw [List.take_of_length_le hend] at Hall
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ne_eq]
        refine ⟨?_, fun q hq => Hall q hq⟩
        rw [Hplen.1, Hif, ← Hlen.1, Hrel.2.2.1]
      rw [ht]
      iapply HΦ
      itrivial
  · have hf : resolvedB tx.body.inputs.val.length ps = false := by
      unfold resolvedB
      have : ps.length ≠ tx.body.inputs.val.length := by
        rw [Hplen.1, ← Hrel.2.2.1, Hlen.1]
        intro h; apply Hif; word
      simp [this]
    rw [hf]
    iapply HΦ
    itrivial

end

end Setup
end TxscriptEngine
end Perennial
