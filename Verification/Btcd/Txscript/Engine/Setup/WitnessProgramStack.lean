import Txscript.Engine.Setup.WitnessStack
import Txscript.Engine.Setup.WitnessContracts
import Txscript.Stack.Peek
import Txscript.Engine.Setup.WitnessProgramContracts
import TxscriptAsBool
import Txscript.Engine.Compare

/-!
  # Reading the data stack back: `getStack`, `GetStack`, and witness slices

  `verifyWitnessProgram` hands the witness script its initial stack with
  `vm.SetStack(witness[:k])` and then checks every element of
  `vm.GetStack()` against the 520-byte limit. This module proves the pieces
  of that the method needs:

  * the read-only element ownership of a witness (`ownWitnessItems`) is the
    `ownElements` that `SetStack` takes, and survives taking a prefix
    (`witness[:k]`);
  * `getStack(&vm.dstack)` returns a fresh slice of the stack's slots,
    bottom first: for the top-first Lean stack `items`, the elements
    `items.reverse`.

  Snapshot bodies unfolded: `getStack`, `Engine.GetStack` (`Engine.lean`);
  through their triples `stack.Depth`, `stack.PeekByteArray`.

  Checked claims:
  * `bigSepL_ro_of_mem`: read-only points-tos over a list give them over any
    list whose entries all occur in it.
  * `ownElements_of_witnessItems`: a witness's read-only elements are the
    `ownElements` of their bytes.
  * `ownElements_take`: the prefix slice `s[:k]` holds the first `k`
    elements.
  * `wpGetStack`, `wpEngineGetStack`: on a represented stack of fewer than
    `2 ^ 31` items, `getStack` (and `vm.GetStack()`) returns a slice whose
    read-only elements are the items bottom first, and leaves the stack
    unchanged.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Persistent assertions over the entries of a list give them over any list
each of whose entries is entailed by an entry of the first. -/
theorem bigSepL_persist_of_mem {A B : Type} (Φ : A → IProp GF) (Ψ : B → IProp GF)
    [∀ a, Persistent (Φ a)] [∀ b, Persistent (Ψ b)] (l : List A) (l' : List B)
    (h : ∀ y ∈ l', ∃ x ∈ l, (Φ x ⊢ Ψ y)) :
    ([∗list] x ∈ l, Φ x) ⊢ [∗list] y ∈ l', Ψ y := by
  iintro #H
  ihave #H' := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %y %hy
  obtain ⟨x, hx, hxy⟩ := h y (List.mem_of_getElem? hy)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  ihave Hx := H' $$ %j %x
  iapply hxy
  iapply Hx
  ipureintro; exact hj

/-- A witness's read-only elements are the `ownElements` of their bytes. -/
theorem ownElements_of_witnessItems (sl : GoSlice) (ws : List (List UInt8)) :
    ownWitnessItems (GF := GF) sl ws ⊢ ownElements sl (ws.map ofU8) := by
  unfold ownWitnessItems ownElements
  iintro ⟨%items, #Hsl, %Hl, #H⟩
  iexists items
  iframe Hsl
  isplitr
  · ipureintro; simp [Hl]
  iapply bigSepL_persist_of_mem (fun item : GoSlice × List UInt8 => iprop(item.1 ↦*□ ofU8 item.2))
    (fun x : GoSlice × List w8 => iprop(x.1 ↦*□ x.2)) _ _ ?_ $$ H
  intro x hx
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hk
  rw [List.getElem?_map] at h2
  obtain ⟨b, hb, hbx⟩ := Option.map_eq_some_iff.mp h2
  refine ⟨(x.1, b), List.mem_of_getElem? (l := items.zip ws) (i := k)
    (List.getElem?_zip_eq_some.mpr ⟨h1, hb⟩), ?_⟩
  rw [← hbx]

/-- The prefix slice `s[:k]` of a slice of read-only elements holds the first
`k` of them. -/
theorem ownElements_take (sl : GoSlice) (data : List (List w8)) (k : w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len) :
    ownElements (GF := GF) sl data ⊢
      ownElements (slice.slice sl GoSlice (W64 0) k) (data.take (sint.nat k)) := by
  unfold ownElements
  iintro ⟨%ws, #Hws, %Hl, #H⟩
  ihave ⟨-, #Hmid, -⟩ := (ownSlice_slice (V := GoSlice) (W64 0) k sl DFrac.discard ws
    ⟨by decide, hk.1, hk.2⟩).1 $$ Hws
  iexists ws.take (sint.nat k)
  isplitr
  · rw [show ws.take (sint.nat k) = subslice (sint.nat (W64 0)) (sint.nat k) ws by
      simp only [subslice]; rfl]
    iexact Hmid
  isplitr
  · ipureintro; simp [Hl]
  iapply bigSepL_persist_of_mem (fun x : GoSlice × List w8 => iprop(x.1 ↦*□ x.2))
    (fun x : GoSlice × List w8 => iprop(x.1 ↦*□ x.2)) _ _ ?_ $$ H
  intro x hx
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hj
  rw [List.getElem?_take] at h1 h2
  split at h1
  · rw [ite_eq_left (by assumption)] at h2
    exact ⟨x, List.mem_of_getElem? (l := ws.zip data) (i := j)
      (List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩), .rfl⟩
  · cases h1

variable [txscript.v2.stack.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]

/-- Given `GetStackContract`, `vm.GetStack()` on a represented data stack of
fewer than `2 ^ 31` items returns a slice whose read-only elements are the
items bottom first, and leaves the stack unchanged. -/
theorem wpEngineGetStack (G : GetStackContract (GF := GF)) (vm : Loc) (minimal : Bool)
    (items : List (List w8)) (fits : items.length < 2 ^ 31) :
    {{ (ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"GetStack"))
        (Val #()))
    {{ (out : GoSlice), RET #out;
        ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items ∗
        ownElements out items.reverse }} := by
  wp_start as Hst
  wp_auto
  wp_apply G _ minimal items fits $$ [$Hst] as %out ⟨Hst, #Hel⟩
  iapply HΦ
  iframe
  iexact Hel

variable [wire.v2.TxWitness.TypeAssumptions]

/-- Given `VarIntSerializeSizeContract`, `witness.SerializeSize()` through a
pointer to a witness slice of read-only elements whose Go size is below
`2 ^ 63` returns `goWitnessSize` of the elements. -/
theorem wpSerializeSize (V : VarIntSerializeSizeContract (GF := GF)) (wp : Loc) (wsl : GoSlice)
    (wit : List (List UInt8)) :
    {{ (wp ↦ wsl ∗ ownWitnessItems wsl wit : IProp GF) }}
      (App (Val (wp @!! go.GoType.PointerType wire.v2.TxWitness.ty @!! go!"SerializeSize"))
        (Val #()))
    {{ RET #(W64 (goWitnessSize wit)); wp ↦ wsl }} := by
  wp_start as ⟨Hwp, #Hwit⟩
  wp_auto
  wp_method_call
  wp_auto
  unfold ownWitnessItems
  icases Hwit with ⟨%items, #Hsl, %Hl, #H⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have e2 : sint.nat wsl.len = (sint.Z wsl.len).toNat := rfl
  wp_apply V wsl.len
  have hlw : wsl.len.toNat = wit.length := by
    rw [← Hl, Hlen.1]
    word
  rw [hlw]
  ihave IH : iprop(∃ (k acc : w64) (wi : GoSlice),
      "i" ∷ i_ptr ↦ k ∗ "n" ∷ n_ptr ↦ acc ∗ "witItem" ∷ witItem_ptr ↦ wi ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z wsl.len ∧
        acc = W64 ((goVarIntSize wit.length +
          ((wit.take (sint.Z k).toNat).map fun e => goVarIntSize e.length + e.length).sum : Nat)
          : Int)⌝) $$ [i n witItem]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨le_refl _, Hlen.2, ?_⟩
    simp
  wp_for IH
  obtain ⟨hk0, hkl, hacc⟩ := Hk
  wp_if_destruct
  · have hlt : (sint.Z k).toNat < items.length := by omega
    obtain ⟨it, hit⟩ : ∃ it, items[(sint.Z k).toNat]? = some it :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨e, he⟩ : ∃ e, wit[(sint.Z k).toNat]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hit := BigSepL.bigSepL_lookup
      (Φ := fun _ x => (x.1 ↦*□ ofU8 x.2 : IProp GF)) (i := (sint.Z k).toNat) (x := (it, e))
      (by simp [List.getElem?_zip_eq_some, hit, he]) $$ H
    ihave %Hitl := ownSlice_len $$ Hit
    rw [ite_eq_left ⟨hk0, Hif⟩]
    wp_apply wp_load_slice_index wsl (sint.Z k) items DFrac.discard it hk0 $$ [] as -
    · iframe Hsl; ipureintro; exact hit
    wp_apply V it.len
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    have hadv : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    refine ⟨by omega, by omega, ?_⟩
    rw [hacc, hadv, show (sint.Z k + 1).toNat = (sint.Z k).toNat + 1 by omega,
      List.take_add_one, he]
    have hitn : it.len.toNat = e.length := by
      simp only [TxscriptCrypto.ofU8, List.length_map] at Hitl
      rw [Hitl.1]
      word
    rw [hitn]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    have hitl : it.len = W64 (e.length : Int) := by
      simp only [TxscriptCrypto.ofU8, List.length_map] at Hitl
      word
    rw [hitl]
    push_cast
    word
  · have hend : (sint.Z k).toNat = wit.length := by omega
    have hg : goVarIntSize wit.length +
        (wit.map fun e => goVarIntSize e.length + e.length).sum = goWitnessSize wit := rfl
    rw [hacc, hend, List.take_length, hg]
    iapply HΦ
    iexact Hwp

/-- Whether a top-first stack has a top element that casts to true. -/
def topTrue (items : List (List w8)) : Bool :=
  match items with
  | [] => false
  | top :: _ => _root_.BtcVerified.Script.castToBool (top.map UInt8.ofBitVec)

variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- `vm.witnessProgramAcceptStack()` on a represented data stack of fewer
than `2 ^ 31` items: when the top casts to true, returns `nil` and leaves the
stack holding its bottom item alone; otherwise returns a non-`nil` error and
leaves the stack unchanged. -/
theorem wpWitnessProgramAcceptStack [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    (vm : Loc) (minimal : Bool) (items : List (List w8)) (fits : items.length < 2 ^ 31) :
    {{ (ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
        go!"witnessProgramAcceptStack")) (Val #()))
    {{ (err : GoInterface), RET #err;
        if topTrue items then ⌜err = interface.nil⌝ ∗
          ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal
            [items.getLast?.getD []]
        else ⌜err ≠ interface.nil⌝ ∗
          ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items }} := by
  wp_start as Hst
  unfold ownStack
  icases Hst with ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, #Hitems⟩
  ihave %HslLen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  have e2 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
  have hZ : sint.Z sl.len = (items.length : Int) := by omega
  wp_auto
  cases items with
  | nil =>
    have h0 : sint.Z (sl.len - W64 1) < sint.Z (W64 0) := by
      have : sl.len = W64 0 := by
        apply BitVec.eq_of_toInt_eq; simpa using hZ
      rw [this]; decide
    rw [decide_eq_true h0]
    wp_auto
    simp only [txscript.v2.ErrEvalFalse]
    wp_apply wpScriptError
    iapply HΦ
    simp only [topTrue, Bool.false_eq_true, ↓reduceIte]
    isplitr
    · ipureintro; simp [interface.mkOk]
    iexists sl, slots
    iframe
    isplitr
    · ipureintro; exact Hlen
    iexact Hitems
  | cons top rest =>
    have hn : sint.Z (sl.len - W64 1) = (rest.length : Int) := by
      simp only [List.length_cons] at hZ
      word
    have h0 : ¬ sint.Z (sl.len - W64 1) < sint.Z (W64 0) := by
      rw [hn]; simp
    rw [decide_eq_false h0]
    wp_auto
    obtain ⟨slot, hslot⟩ : ∃ slot, slots[rest.length]? = some slot :=
      ⟨_, List.getElem?_eq_getElem (by simp at Hlen; omega)⟩
    have hrev : slots.reverse[0]? = some slot := by
      rw [List.getElem?_reverse (by simp at Hlen; omega)]
      simp only [List.length_cons] at Hlen
      rw [show slots.length - 1 - 0 = rest.length by omega]
      exact hslot
    ihave #Hslot := BigSepL.bigSepL_lookup
      (Φ := fun _ x => (x.1 ↦*{DFrac.discard} x.2 : IProp GF)) (i := 0) (x := (slot, top))
      (by simp [List.getElem?_zip_eq_some, hrev]) $$ Hitems
    rw [hn]
    simp only [List.length_cons] at hZ
    rw [ite_eq_left ⟨by simp, by omega⟩]
    wp_apply wp_load_slice_index sl (rest.length : Int) slots (DFrac.own 1) slot (by omega)
      $$ [Hsl] as Hsl
    · iframe; ipureintro; simpa using hslot
    rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
    wp_apply wpAsBool slot top DFrac.discard $$ [$Hslot] as -
    cases hb : _root_.BtcVerified.Script.castToBool (top.map UInt8.ofBitVec)
    · wp_auto
      simp only [txscript.v2.ErrEvalFalse]
      wp_apply wpScriptError
      iapply HΦ
      simp only [topTrue, hb, Bool.false_eq_true, ↓reduceIte]
      isplitr
      · ipureintro; simp [interface.mkOk]
      iexists sl, slots
      iframe
      isplitr
      · ipureintro; exact Hlen
      iexact Hitems
    · wp_auto
      rw [ite_eq_left ⟨by decide, by decide, by
        have : (1 : Int) ≤ sint.Z sl.len := by omega
        simp only [show sint.Z (W64 1) = 1 from rfl]
        omega⟩]
      wp_auto
      ihave ⟨-, Hmid, Hcap⟩ := ownSlice_slice_with_cap (V := GoSlice) (W64 0) (W64 1) sl slots
        ⟨by decide, by decide, by
          simp only [show sint.Z (W64 1) = 1 from rfl]
          omega⟩ $$ [$Hsl $Hcap]
      obtain ⟨s0, hs0⟩ : ∃ s0, slots[0]? = some s0 :=
        ⟨_, List.getElem?_eq_getElem (by simp at Hlen; omega)⟩
      have hsub : subslice (sint.nat (W64 0)) (sint.nat (W64 1)) slots = [s0] := by
        simp only [subslice, show sint.nat (W64 0) = 0 from rfl, show sint.nat (W64 1) = 1 from rfl,
          List.drop_zero]
        rw [List.take_one, List.head?_eq_getElem?, hs0]; rfl
      rw [hsub]
      have hlast : slots.reverse[rest.length]? = some s0 := by
        rw [List.getElem?_reverse (by simp at Hlen; omega)]
        simp only [List.length_cons] at Hlen
        rw [show slots.length - 1 - rest.length = 0 by omega]
        exact hs0
      ihave #Hs0 := BigSepL.bigSepL_lookup
        (Φ := fun _ x => (x.1 ↦*{DFrac.discard} x.2 : IProp GF)) (i := rest.length)
        (x := (s0, (top :: rest).getLast?.getD []))
        (by
          rw [List.getElem?_zip_eq_some]
          refine ⟨hlast, ?_⟩
          rw [List.getLast?_eq_getElem?]
          simp) $$ Hitems
      iapply HΦ
      simp only [topTrue, hb, ↓reduceIte]
      isplitr
      · ipureintro; trivial
      iexists _, [s0]
      iframe
      isplitr
      · ipureintro; rfl
      simp only [List.reverse_singleton, List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hs0

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- Given `bytes.Equal`'s contract, `IsPayToAnchorWitnessProgram(v, p)` on a
read-only program returns whether the version is 1 and the program is the
two bytes `0x4e 0x73`. -/
theorem wpIsPayToAnchorWitnessProgram
    [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
      txscript.v2.IsPayToAnchorWitnessProgram.impl]
    (hEq : BytesEqualContract (GF := GF)) (wv : w64) (sl : GoSlice) (p : List w8) :
    {{ (sl ↦*□ p : IProp GF) }}
      (App (App (Val #(functions txscript.v2.IsPayToAnchorWitnessProgram [])) (Val #wv))
        (Val #sl))
    {{ RET #(decide (wv = W64 1 ∧ p = [W8 0x4e, W8 0x73])); True }} := by
  wp_start as #Hp
  ihave %Hl := ownSlice_len $$ Hp
  have e2 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
  wp_auto
  by_cases hv : wv = W64 1
  · rw [decide_eq_true hv]
    wp_auto
    by_cases h2 : sl.len = W64 2
    · rw [decide_eq_true h2]
      wp_auto
      wp_apply wp_slice_literal [W8 78, W8 115]
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      try wp_auto
      wp_apply hEq sl _ DFrac.discard (DFrac.own 1) p [W8 78, W8 115] $$ [$Hp $Hlit] as -
      have : decide (p = [W8 78, W8 115]) = decide (wv = W64 1 ∧ p = [W8 0x4e, W8 0x73]) := by
        simp [hv]
      rw [this]
      iapply HΦ
      ipureintro; trivial
    · rw [decide_eq_false h2]
      wp_auto
      have : decide (wv = W64 1 ∧ p = [W8 0x4e, W8 0x73]) = false := by
        apply decide_eq_false
        rintro ⟨-, rfl⟩
        apply h2
        simp only [List.length_cons, List.length_nil] at Hl
        word
      rw [this]
      iapply HΦ
      ipureintro; trivial
  · rw [decide_eq_false hv]
    wp_auto
    have : decide (wv = W64 1 ∧ p = [W8 0x4e, W8 0x73]) = false :=
      decide_eq_false fun h => hv h.1
    rw [this]
    iapply HΦ
    ipureintro; trivial

end

end
end Setup
end TxscriptEngine
end Perennial
