import Txscript.Stack.Peek
import Txscript.Stack.SliceInt32
import Txscript.Stack.ListLemmas

/-!
  # Removing an item: `nipN`

  `nipN(idx)` is the one stack method that reslices. After the same bounds
  check as `PeekByteArray` it reads `so := s.stk[sz-idx-1]` and removes that
  slot in one of three ways:

  * `idx == 0`: `s.stk = s.stk[:sz-1]`;
  * `idx == sz-1`: `copy(s.stk, s.stk[1:])` shifts the slots down in place,
    then `s.stk = s.stk[:sz-1]`;
  * otherwise `s.stk = append(s.stk[:sz-idx-1], s.stk[sz-idx:sz]...)`, an
    in-place deletion through overlapping slices.

  Each branch leaves `slots.eraseIdx (sz-1-idx)`, which in the interpreter's
  top-first order is `items.eraseIdx idx`. The proofs use Perennial's
  `wp_slice_copy_within` (overlapping `copy`) and `wp_slice_delete_range`
  (overlapping `append`), and `ownSlice_slice_with_cap` to hand the cut-off
  slots back to the capacity, which `ownStack` owns in full.

  The bounds `sz-1`, `sz-idx-1` and `sz-idx` are `int32`, and Goose passes
  them to the slice instruction unconverted; `SliceInt32Semantics` supplies
  the Go rule for those (see `SliceInt32.lean`). The stack keeps ownership of
  every item, so removing one only drops a persistent pair from the item
  conjunction.

  Checked claims:
  * A slot slice with one slot erased, with the original items' ownership,
    represents the items with the matching item erased.
  * `copy(s, s[1:])` shifts a slice's elements down by one place.
  * `ownStack` unfolds to and folds from its struct fields, slot slice and
    item ownership.
  * `nipN(idx)` on a represented stack of fewer than `2 ^ 31` items returns
    item `idx` and the nil error and leaves `items.eraseIdx idx` when
    `0 ≤ idx < len`, and returns the nil slice and
    `stackError "index is invalid for stack size"` with the stack unchanged
    otherwise.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions]

local notation "stackField" => structFieldRef txscript.v2.stack

omit [SliceInt32Semantics] [txscript.v2.stack.TypeAssumptions] in
/-- A stack struct holding a slice of the slots with the one for item `i`
erased, given ownership of the original items, represents the items with
item `i` erased. -/
theorem ownStack_eraseIdx (s : Loc) (minimal : Bool) (items : List (List w8))
    (sl : GoSlice) (slots : List GoSlice) (i : Nat) (hlen : slots.length = items.length)
    (hi : i < items.length) :
    (stackField go!"stk" s ↦ sl ∗ stackField go!"verifyMinimalData" s ↦ minimal ∗
      sl ↦* slots.eraseIdx (slots.length - 1 - i) ∗ ownSliceCap GoSlice sl (DFrac.own 1) ∗
      ([∗list] slot ∈ slots.reverse.zip items, slot.1 ↦*{DFrac.discard} slot.2) : IProp GF) ⊢
      ownStack s minimal (items.eraseIdx i) := by
  iintro ⟨Hstk, Hmin, Hsl, Hcap, Hitems⟩
  unfold ownStack
  iexists sl, slots.eraseIdx (slots.length - 1 - i)
  iframe
  isplitr
  · ipureintro
    rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt hi, hlen]
  · rw [List.reverse_eraseIdx_of_lt _ _ (by omega),
      show slots.length - 1 - (slots.length - 1 - i) = i by omega,
      List.zip_eraseIdx_eraseIdx _ _ _ (by simp [hlen])]
    iapply BigSepL.bigSepL_of_sublist (List.eraseIdx_sublist _ _) $$ Hitems

omit [SliceInt32Semantics] [txscript.v2.stack.TypeAssumptions] in
/-- `copy(s, s[1:])` shifts every element of `s` down by one place, leaving the
last element where it was. -/
theorem wp_slice_copy_shift_down {st t : go.GoType} [st ↓u go.SliceType t] {V : Type}
    [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (hpos : 1 ≤ vs.length) :
    {{ (sl ↦* vs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #sl))
        (Val #(slice.slice sl V (W64 1) sl.len)))
    {{ (n : w64), RET #n; sl ↦* (vs.drop 1 ++ vs.drop (vs.length - 1)) }} := by
  wp_start_folded as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have Hone : sint.Z (W64 1) ≤ sint.Z sl.len := by
    have : sint.Z (W64 1) = 1 := rfl
    rw [this]; rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl] at hpos
    omega
  conv in (Val #sl) => rw [slice_slice_trivial (V := V) sl]
  wp_apply wp_slice_copy_within sl vs (W64 0) sl.len (W64 1) sl.len
    ⟨by decide, Hlen.2, le_refl _⟩ ⟨by decide, Hone, le_refl _⟩ $$ [$Hs] as %n ⟨-, Hs⟩
  iapply HΦ
  iExactEq Hs
  rw [← Hlen.1, List.take_zero, List.nil_append, List.drop_length, List.append_nil, Nat.sub_zero,
    subslice, subslice, List.take_length, List.take_of_length_le (by simp), List.drop_zero]

omit [SliceInt32Semantics] [txscript.v2.stack.TypeAssumptions] in
/-- Unfold a represented stack into its struct fields, slot slice and items. -/
theorem ownStack_elim (s : Loc) (minimal : Bool) (items : List (List w8)) :
    (ownStack s minimal items : IProp GF) ⊢
      ∃ (sl : GoSlice) (slots : List GoSlice),
        stackField go!"stk" s ↦ sl ∗
        stackField go!"verifyMinimalData" s ↦ minimal ∗
        sl ↦* slots ∗ ownSliceCap GoSlice sl (DFrac.own 1) ∗
        ⌜slots.length = items.length⌝ ∗
        [∗list] slot ∈ slots.reverse.zip items, slot.1 ↦*{DFrac.discard} slot.2 := by
  unfold ownStack; exact .rfl

omit [SliceInt32Semantics] [txscript.v2.stack.TypeAssumptions] in
/-- Fold struct fields, a slot slice and the items' bytes into a represented
stack. -/
theorem ownStack_intro (s : Loc) (minimal : Bool) (items : List (List w8)) (sl : GoSlice)
    (slots : List GoSlice) :
    (stackField go!"stk" s ↦ sl ∗
        stackField go!"verifyMinimalData" s ↦ minimal ∗
        sl ↦* slots ∗ ownSliceCap GoSlice sl (DFrac.own 1) ∗
        ⌜slots.length = items.length⌝ ∗
        [∗list] slot ∈ slots.reverse.zip items, slot.1 ↦*{DFrac.discard} slot.2 : IProp GF) ⊢
      ownStack s minimal items := by
  iintro H
  unfold ownStack
  iexists sl, slots
  iexact H

variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- Given a represented stack of fewer than `2 ^ 31` items, the translated
`nipN(idx)` removes and returns item `idx` (counted from the top) when there is
one: it returns that item's slice, the nil error, and the stack representing
`items.eraseIdx idx`. For a negative or too large `idx` it returns the nil
slice and the `ErrInvalidStackOperation` error and leaves the stack as it
was. -/
theorem wpInternalNipN (s : Loc) (minimal : Bool) (items : List (List w8)) (idx : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"nipN"))
        (Val #idx))
    {{ (so : GoSlice) (err : GoInterface), RET (PairV #so #err);
       match stackItem items idx with
       | some item => ⌜err = interface.nil⌝ ∗ so ↦*□ item ∗
           ownStack s minimal (items.eraseIdx (sint.Z idx).toNat)
       | none => ⌜so = slice.nil ∧ err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  icases ownStack_elim s minimal items $$ Hstack with
    ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, #Hitems⟩
  ihave %HslLen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  have HlenZ : sint.Z sl.len = (items.length : Int) := by
    rw [← Hlen, HslLen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]
    omega
  have HszZ : sint.Z (W32 (sint.Z sl.len)) = (items.length : Int) := by
    rw [HlenZ]; word
  wp_auto
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidStackOperation]
    wp_apply wpScriptError
    have Hnone : stackItem items idx = none := by
      simp only [stackItem]; split_ifs with h
      · exact absurd h (by simp at Hif; omega)
      · rfl
    rw [Hnone]
    dsimp only
    iapply HΦ
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · iapply ownStack_intro
      iframe
      isplitr
      · ipureintro; exact Hlen
      · iexact Hitems
  · wp_if_destruct
    · simp only [txscript.v2.ErrInvalidStackOperation]
      wp_apply wpScriptError
      have Hnone : stackItem items idx = none := by
        simp only [stackItem]; split_ifs with h
        · apply List.getElem?_eq_none
          have : sint.Z (W32 (sint.Z sl.len) - W32 1) = (items.length : Int) - 1 := by
            rw [HlenZ]; word
          omega
        · rfl
      rw [Hnone]
      dsimp only
      iapply HΦ
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      · iapply ownStack_intro
        iframe
        isplitr
        · ipureintro; exact Hlen
        · iexact Hitems
    · rename_i Hneg
      have Hnonneg : 0 ≤ sint.Z idx := by simp at Hneg; omega
      have Hlt : sint.Z idx < items.length := by
        have : sint.Z (W32 (sint.Z sl.len) - W32 1) = (items.length : Int) - 1 := by
          rw [HlenZ]; word
        omega
      have Hk : sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1))) =
          (items.length : Int) - 1 - sint.Z idx := by
        rw [HlenZ]; word
      have Hbound : 0 ≤ (items.length : Int) - 1 - sint.Z idx ∧
          (items.length : Int) - 1 - sint.Z idx < sint.Z sl.len := by omega
      rw [Hk]
      simp only [Hbound, _root_.and_self, ↓reduceIte]
      have HkNat : ((items.length : Int) - 1 - sint.Z idx).toNat =
          slots.length - 1 - (sint.Z idx).toNat := by omega
      have Hslot : slots[((items.length : Int) - 1 - sint.Z idx).toNat]? =
          some (slots.reverse[(sint.Z idx).toNat]'(by simp; omega)) := by
        rw [HkNat, List.getElem_reverse]
        exact List.getElem?_eq_getElem _
      have Hzip : (slots.reverse.zip items)[(sint.Z idx).toNat]? =
          some (slots.reverse[(sint.Z idx).toNat]'(by simp; omega),
            items[(sint.Z idx).toNat]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
      ihave #Hitem := BigSepL.bigSepL_lookup Hzip $$ Hitems
      have Hsome : stackItem items idx = some items[(sint.Z idx).toNat] := by
        simp only [stackItem, Hnonneg, ↓reduceIte]
        exact List.getElem?_eq_getElem _
      rw [Hsome]
      dsimp only
      wp_apply wp_load_slice_index sl _ slots (DFrac.own 1)
        (slots.reverse[(sint.Z idx).toNat]'(by simp; omega)) Hbound.1 $$ [Hsl] with Hsl
      · iframe; ipureintro; exact Hslot
      -- The new length `sz - 1` of the two resliced branches, as an `int`.
      have Hm : sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) =
          (items.length : Int) - 1 := by
        rw [HlenZ]; word
      have Hb : 0 ≤ sint.Z (W64 0) ∧
          sint.Z (W64 0) ≤ sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) ∧
          sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) ≤ sint.Z sl.cap := by
        rw [Hm, show sint.Z (W64 0) = 0 from rfl]; refine ⟨le_refl _, by omega, by omega⟩
      have Hm' : sint.nat (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) = slots.length - 1 := by
        rw [show sint.nat (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) =
          (sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1)))).toNat from rfl, Hm]
        omega
      wp_if_destruct
      · -- `nipN(0)`: reslice off the last slot.
        simp only [Hb]
        ihave ⟨-, Hsl, Hcap⟩ := ownSlice_slice_with_cap (W64 0)
          (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) sl slots
          ⟨by decide, Hb.2.1, by rw [Hm]; omega⟩ $$ [$Hsl $Hcap]
        wp_auto
        simp only [show (sint.Z (W32 0)).toNat = 0 from rfl]
        iapply HΦ
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hitem
        iapply ownStack_eraseIdx s minimal items _ slots _ Hlen (by simp at Hlt ⊢; omega)
        iframe
        isplitl [Hsl]
        · iExactEq Hsl
          rw [Hm', show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, subslice, List.drop_zero,
            List.eraseIdx_eq_take_drop_succ, Nat.sub_add_cancel (by simp at Hlt; omega),
            List.drop_length, List.append_nil]
        · iexact Hitems
      · wp_if_destruct
        · -- `nipN(sz - 1)`: shift the slots down over the bottom one, then reslice.
          rename_i Hnz
          have Hi : (sint.Z (W32 (sint.Z sl.len) - W32 1)).toNat = items.length - 1 := by
            have : sint.Z (W32 (sint.Z sl.len) - W32 1) = (items.length : Int) - 1 := by
              rw [HlenZ]; word
            omega
          have Htwo : 2 ≤ slots.length := by
            have : sint.Z (W32 (sint.Z sl.len) - W32 1) = (items.length : Int) - 1 := by
              rw [HlenZ]; word
            have : sint.Z (W32 (sint.Z sl.len) - W32 1) ≠ 0 := fun h => Hnz (by word)
            omega
          have Hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sl.len ∧
              sint.Z sl.len ≤ sint.Z sl.cap := ⟨by decide, by
                rw [HlenZ, show sint.Z (W64 1) = 1 from rfl]; omega, Hwf.2⟩
          simp only [Hb1, _root_.and_self, ↓reduceIte]
          wp_auto
          wp_apply wp_slice_copy_shift_down sl slots (by omega) $$ [$Hsl] as %n Hsl
          simp only [Hb]
          ihave ⟨-, Hsl, Hcap⟩ := ownSlice_slice_with_cap (W64 0)
            (W64 (sint.Z (W32 (sint.Z sl.len) - W32 1))) sl _
            ⟨by decide, Hb.2.1, by rw [Hm]; omega⟩ $$ [$Hsl $Hcap]
          wp_auto
          simp only [Hi]
          iapply HΦ
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hitem
          iapply ownStack_eraseIdx s minimal items _ slots _ Hlen (by omega)
          iframe
          isplitl [Hsl]
          · iExactEq Hsl
            rw [Hm', show sint.nat (W64 0) = 0 from rfl, subslice, List.drop_zero,
              show slots.length - 1 - (items.length - 1) = 0 by omega, List.eraseIdx_zero,
              List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
              List.drop_one]
          · iexact Hitems
        · -- `nipN(idx)` in the middle: append the slots above onto the slots below.
          have Hj : sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx))) =
              (items.length : Int) - sint.Z idx := by
            rw [HlenZ]; word
          have Hsz : W64 (sint.Z (W32 (sint.Z sl.len))) = sl.len := by
            rw [HlenZ]; rw [← HlenZ]; word
          have Hb3 : 0 ≤ sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx))) ∧
              sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx))) ≤ sint.Z sl.len ∧
              sint.Z sl.len ≤ sint.Z sl.cap := by
            rw [Hj]; omega
          rw [Hsz]
          simp only [Hb3, _root_.and_self, ↓reduceIte]
          wp_auto
          have Hb4 : 0 ≤ sint.Z (W64 0) ∧
              sint.Z (W64 0) ≤ sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1))) ∧
              sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1))) ≤ sint.Z sl.cap := by
            rw [Hk, show sint.Z (W64 0) = 0 from rfl]; omega
          simp only [Hb4, _root_.and_self, ↓reduceIte]
          wp_auto
          wp_apply wp_slice_delete_range sl slots
            (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1)))
            (W64 (sint.Z (W32 (sint.Z sl.len) - idx))) ⟨by rw [Hk]; omega, by rw [Hk, Hj]; omega,
              by rw [Hj]; omega⟩ $$ [$Hsl $Hcap] as %sl' ⟨Hsl, Hcap⟩
          iapply HΦ
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hitem
          iapply ownStack_eraseIdx s minimal items _ slots _ Hlen (by omega)
          iframe
          isplitl [Hsl]
          · iExactEq Hsl
            have Hi' : sint.nat (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1))) =
                slots.length - 1 - (sint.Z idx).toNat := by
              rw [show sint.nat (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1))) =
                (sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx - W32 1)))).toNat from rfl, Hk]
              omega
            have Hj' : sint.nat (W64 (sint.Z (W32 (sint.Z sl.len) - idx))) =
                slots.length - 1 - (sint.Z idx).toNat + 1 := by
              rw [show sint.nat (W64 (sint.Z (W32 (sint.Z sl.len) - idx))) =
                (sint.Z (W64 (sint.Z (W32 (sint.Z sl.len) - idx)))).toNat from rfl, Hj]
              omega
            rw [Hi', Hj', List.eraseIdx_eq_take_drop_succ]
          · iexact Hitems
end
end Perennial
