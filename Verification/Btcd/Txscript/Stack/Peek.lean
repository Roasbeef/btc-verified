import Txscript.Stack.Depth
import TxscriptScriptNum

/-!
  # Reading an item below the top

  `PeekByteArray(idx)` computes `sz := int32(len(s.stk))`, rejects
  `idx < 0 || idx >= sz` with `scriptError(ErrInvalidStackOperation, …)`, and
  otherwise returns the slot `s.stk[len(s.stk)-int(idx)-1]`, indexed with an
  `int` since fork commit `c15308e`. In the interpreter's top-first
  list that is `items[idx]`; `stackItem items idx` is that lookup with the
  signed check. The triple assumes fewer than `2 ^ 31` items, so `sz` is the
  exact count the bounds check compares `idx` against.

  The error is pinned: `stackError d` is the `error` interface holding the
  `Error` struct with code 28 (`ErrInvalidStackOperation`) and description
  `d`. The returned slot aliases the stack: the caller gets the item's bytes
  at the persistent read-only fraction, the stack keeps its own.

  Checked claims:
  * `PeekByteArray(idx)` on a represented stack returns the nil error and a
    slice holding `items[idx]` when `0 ≤ idx < len`, and the nil slice and
    `stackError "index is invalid for stack size"` otherwise; the stack is
    unchanged either way.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- The item `idx` places below the top of `items`, if `idx` is a valid index. -/
def stackItem (items : List (List w8)) (idx : w32) : Option (List w8) :=
  if 0 ≤ sint.Z idx then items[(sint.Z idx).toNat]? else none

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The Go error value `scriptError(ErrInvalidStackOperation, description)`
converted to the `error` interface. -/
noncomputable def stackError (description : GoString) : GoInterface :=
  interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 28) description)

variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- On a represented stack of fewer than `2 ^ 31` items, `PeekByteArray(idx)`
returns the nil error and a read-only slice holding item `idx` (counted from the
top) when there is one, and otherwise the nil slice and the
`ErrInvalidStackOperation` error; the stack is unchanged either way. -/
theorem wpPeekByteArray (s : Loc) (minimal : Bool) (items : List (List w8)) (idx : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PeekByteArray"))
        (Val #idx))
    {{ (so : GoSlice) (err : GoInterface), RET (PairV #so #err); ownStack s minimal items ∗
       match stackItem items idx with
       | some item => ⌜err = interface.nil⌝ ∗ so ↦*□ item
       | none => ⌜so = slice.nil ∧ err = stackError go!"index is invalid for stack size"⌝ }} := by
  wp_start as Hstack
  unfold ownStack
  icases Hstack with ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, #Hitems⟩
  ihave %HslLen := ownSlice_len $$ Hsl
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
    isplitl
    · iexists sl, slots
      iframe
      isplitr
      · ipureintro; exact Hlen
      · iexact Hitems
    · ipureintro; exact ⟨rfl, rfl⟩
  · wp_if_destruct
    · simp only [txscript.v2.ErrInvalidStackOperation]
      wp_apply wpScriptError
      have Hnone : stackItem items idx = none := by
        simp only [stackItem]; split_ifs with h
        · apply List.getElem?_eq_none; rw [HszZ] at Hif; omega
        · rfl
      rw [Hnone]
      dsimp only
      iapply HΦ
      isplitl
      · iexists sl, slots
        iframe
        isplitr
        · ipureintro; exact Hlen
        · iexact Hitems
      · ipureintro; exact ⟨rfl, rfl⟩
    · rename_i Hneg
      rw [HszZ] at Hif
      have Hnonneg : 0 ≤ sint.Z idx := by simp at Hneg; omega
      have Hlt : (sint.Z idx).toNat < items.length := by omega
      have Hk : sint.Z (sl.len - W64 (sint.Z idx) - W64 1) =
          (items.length : Int) - 1 - sint.Z idx := by
        have := HlenZ; word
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
      wp_apply wp_load_slice_index sl _ slots (DFrac.own 1)
        (slots.reverse[(sint.Z idx).toNat]'(by simp; omega)) Hbound.1 $$ [Hsl] with Hsl
      · iframe; ipureintro; exact Hslot
      have Hzip : (slots.reverse.zip items)[(sint.Z idx).toNat]? =
          some (slots.reverse[(sint.Z idx).toNat]'(by simp; omega),
            items[(sint.Z idx).toNat]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
      ihave Hitem := BigSepL.bigSepL_lookup Hzip $$ Hitems
      have Hsome : stackItem items idx = some items[(sint.Z idx).toNat] := by
        simp only [stackItem, Hnonneg, ↓reduceIte]
        exact List.getElem?_eq_getElem _
      rw [Hsome]
      dsimp only
      iapply HΦ
      isplitl
      · iexists sl, slots
        iframe
        isplitr
        · ipureintro; exact Hlen
        · iexact Hitems
      · isplitr
        · ipureintro; rfl
        · iexact Hitem
end
end Perennial
