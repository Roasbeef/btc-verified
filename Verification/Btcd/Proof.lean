import BtcdGoose
import Unix
import Perennial.Golang.Theory.IfJoin
import BtcVerified.Impl.Btcd.Finality

/-!
  # Absolute finality in the translated btcd helper

  Each field address denotes the corresponding Go field in the initialized
  package. The proof only reads the message, the input slice and its entries.

  Checked claims:
  * The translated accessor returns the represented wire message.
  * On return the helper produces the word-level verdict and restores every
    input resource, including on exits from inside the range loop.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [MethodUnfold (go.GoType.PointerType btcutil.v2.Tx.ty) go!"MsgTx" btcutil.v2.Tx.MsgTx.impl]

variable [go.UnderlyingDirectedEq btcutil.v2.Tx.ty btcutil.v2.Tx.underlying]
variable [go.TypeReprUnderlying btcutil.v2.Tx.underlying btcutil.v2.Tx]

local notation "wrapperField" => structFieldRef btcutil.v2.Tx

/-- The translated accessor returns the stored message pointer. -/
theorem wpMsgTx (tx msg : Loc) :
    {{ (wrapperField go!"msgTx" tx ↦ msg : IProp GF) }}
      (App (Val (tx @!! go.GoType.PointerType btcutil.v2.Tx.ty @!! go!"MsgTx")) (Val #()))
    {{ RET #msg; wrapperField go!"msgTx" tx ↦ msg }} := by
  wp_start as Hmsg
  wp_auto
  iapply HΦ $$ Hmsg

variable [time.Assumptions]
variable [go.UnderlyingDirectedEq wire.v2.MsgTx.ty wire.v2.MsgTx.underlying]
variable [go.TypeReprUnderlying wire.v2.MsgTx.underlying wire.v2.MsgTx]
variable [go.UnderlyingDirectedEq wire.v2.TxIn.ty wire.v2.TxIn.underlying]
variable [go.TypeReprUnderlying wire.v2.TxIn.underlying wire.v2.TxIn]

local notation "messageField" => structFieldRef wire.v2.MsgTx
local notation "inputField" => structFieldRef wire.v2.TxIn

/-- Ownership of the sequence field in each input slot, at the caller's fraction. -/
noncomputable abbrev inputSequences (dq : DFrac) (ps : List Loc)
    (sequence : Loc → w32) : IProp GF :=
  iprop([∗list] p ∈ ps, inputField go!"Sequence" p ↦{dq} sequence p)

/-- On a stable represented transaction the translated btcd function returns
the word-level finality verdict and preserves the slice of input pointers. -/
theorem wpIsFinalizedTransaction (tx msg : Loc) (lock height : w32) (t : time.Time)
    (sl : GoSlice) (ps : List Loc) (dq : DFrac) (sequence : Loc → w32) :
    {{ (wrapperField go!"msgTx" tx ↦ msg ∗ messageField go!"LockTime" msg ↦ lock ∗
        messageField go!"TxIn" msg ↦ sl ∗ sl ↦* ps ∗
        inputSequences dq ps sequence : IProp GF) }}
      (App (App (App (Val blockchain.IsFinalizedTransaction.impl) (Val #tx)) (Val #height))
        (Val #t))
    {{ RET #(_root_.BtcVerified.Impl.Btcd.finality lock height t.unixSeconds (ps.map sequence));
       wrapperField go!"msgTx" tx ↦ msg ∗ messageField go!"LockTime" msg ↦ lock ∗
       messageField go!"TxIn" msg ↦ sl ∗ sl ↦* ps ∗ inputSequences dq ps sequence }} := by
  wp_start as ⟨Hmsg, Hlock, Hinputs, Hsl, Hslots⟩
  wp_auto
  wp_apply (wpMsgTx tx msg) $$ [$Hmsg] as Hmsg
  wp_if_destruct
  · simp [_root_.BtcVerified.Impl.Btcd.finality]
    iapply HΦ
    iframe
  have nz : lock ≠ 0 := ‹_›
  simp only [_root_.BtcVerified.Impl.Btcd.finality, _root_.BtcVerified.Impl.Btcd.scanSequences_result, ite_eq_right nz]
  let cutoff : w64 := if (lock.toNat : Int) < 500000000 then W64 height.toInt else t.unixSeconds
  wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ blockTimeOrHeight_ptr ↦ cutoff))
    with [blockTimeOrHeight blockHeight blockTime]
  · have ht : (lock.toNat : Int) < 500000000 := Hif
    simp only [cutoff, ite_eq_left ht]
    iframe
  · have ht : ¬ (lock.toNat : Int) < 500000000 := Hif
    wp_apply time.Time.wp_ptr_Unix_exact $$ [$blockTime] as blockTime
    simp only [cutoff, ite_eq_right ht]
    iframe
  iintro %v ⟨%hv, Hcut⟩
  subst v
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left Hif]
    iapply HΦ
    iframe
  rw [ite_eq_right Hif]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  change ps.length = (sint.Z sl.len).toNat ∧ 0 ≤ sint.Z sl.len at Hlen
  ihave HI : iprop(∃ (i : w64) (old : Loc),
      "i" ∷ i_ptr ↦ i ∗ "txIn" ∷ txIn_ptr ↦ old ∗
      "%Hindex" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ (ps.length : Int)⌝ ∗
      "%Hprefix" ∷ ⌜∀ (j : Nat) (p : Loc), j < (sint.Z i).toNat →
        ps[j]? = some p → sequence p = W32 4294967295⌝) $$ [i txIn]
  · iexists (W64 0), (zero_val Loc)
    iframe
    ipureintro
    simp [sint.Z]
  wp_for HI
  by_cases live : sint.Z i < sint.Z sl.len
  · rw [show decide (sint.Z i < sint.Z sl.len) = true from decide_eq_true live]
    simp only [ite_true, eq_self]
    wp_auto
    have inBounds : (sint.Z i).toNat < ps.length := by omega
    obtain ⟨p, hp⟩ : ∃ p, ps[(sint.Z i).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem inBounds⟩
    icases (BigSepL.bigSepL_lookup_acc (Φ := fun _ y =>
        (inputField go!"Sequence" y ↦{dq} sequence y : IProp GF)) hp).1 $$ Hslots
      with ⟨Hslot, Hback⟩
    rw [ite_eq_left ⟨Hindex.1, live⟩]
    wp_apply wp_load_slice_index sl (sint.Z i) ps _ p Hindex.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hp
    ihave Hslots := Hback $$ %p Hslot
    have restored : ps.set (sint.Z i).toNat p = ps := by
      obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp hp
      rw [← eq]
      exact List.set_getElem_self bound
    rw [restored]
    wp_if_destruct
    · have advance : sint.Z (i + W64 1) = sint.Z i + 1 :=
        (_root_.BtcVerified.Impl.Btcd.rangeIndex_progress i sl.len Hindex.1 live).1
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      rw [advance]
      refine ⟨by omega, ?_⟩
      intro j ptr hj hptr
      by_cases earlier : j < (sint.Z i).toNat
      · exact Hprefix j ptr earlier hptr
      · have eqIndex : j = (sint.Z i).toNat := by omega
        subst j
        rw [hp] at hptr
        cases hptr
        exact Hif
    · have rejected : (ps.map sequence).all (· == 0xffffffff) = false := by
        apply Bool.eq_false_iff.mpr
        intro every
        have member : sequence p ∈ ps.map sequence := List.mem_map.mpr
          ⟨p, List.mem_of_getElem? hp, rfl⟩
        exact Hif (beq_iff_eq.mp (List.all_eq_true.mp every _ member))
      rw [rejected]
      wp_for_post
      iapply HΦ
      iframe
  · rw [show decide (sint.Z i < sint.Z sl.len) = false from decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    have doneAll : (ps.map sequence).all (· == 0xffffffff) = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp_apply, beq_iff_eq]
      intro p hp
      obtain ⟨j, bound, rfl⟩ := List.getElem_of_mem hp
      exact Hprefix j _ (by omega) (List.getElem?_eq_getElem bound)
    rw [doneAll]
    iapply HΦ
    iframe

end
end Perennial
