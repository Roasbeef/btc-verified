import Txscript.Stack.Nip
import TxscriptAsBool

/-!
  # Popping items

  `PopByteArray` is `nipN(0)` and `NipN(idx)` is `nipN(idx)` without the
  returned slice. `PopBool` and `PopInt` pop and then convert: `PopBool`
  returns `asBool` of the item, which `wpAsBool` proves is `castToBool`;
  `PopInt` returns `MakeScriptNum(item, s.verifyMinimalData,
  maxScriptNumLen)` with `maxScriptNumLen = 4`, which `wpMakeScriptNum`
  proves is `ScriptNum.read minimal 4`. The interpreter's `readNumber` is
  `ScriptNum.read false 4`; the fork passes the stack's flag instead, so the
  two agree exactly when the flag is off (MINIMALDATA is policy).

  The item is popped before it is converted, so a failed number conversion
  still leaves the stack without its top item, as in Go.

  Checked claims:
  * `PopByteArray` on a nonempty stack returns the top item and the nil error
    and leaves the rest; on an empty stack it returns the nil slice and
    `stackError "index is invalid for stack size"`.
  * `NipN(idx)` leaves `items.eraseIdx idx` with the nil error when item
    `idx` exists, and the same error and an unchanged stack otherwise.
  * `PopBool` returns `castToBool` of the top item and the nil error and
    leaves the rest; on an empty stack `(false, stackError …)`.
  * `PopInt` leaves the rest of a nonempty stack and returns `(n, nil)` with
    `n` the value `ScriptNum.read minimal 4` decodes, or `(0, err)` with a
    non-nil `err` when it fails; on an empty stack `(0, stackError …)`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- On a represented stack of fewer than `2 ^ 31` items, `PopByteArray`
returns the top item and the nil error and leaves the rest of the stack; on an
empty stack it returns the nil slice and the `ErrInvalidStackOperation`
error. -/
theorem wpPopByteArray (s : Loc) (minimal : Bool) (items : List (List w8))
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PopByteArray"))
        (Val #()))
    {{ (so : GoSlice) (err : GoInterface), RET (PairV #so #err);
       match items with
       | item :: rest => ⌜err = interface.nil⌝ ∗ so ↦*□ item ∗ ownStack s minimal rest
       | [] => ⌜so = slice.nil ∧ err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal [] }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpInternalNipN s minimal items (W32 0) fits $$ [$Hstack] as %so %err Hpost
  iapply HΦ
  have zero : sint.Z (W32 0) = 0 := rfl
  cases items with
  | nil => simp only [stackItem, zero, le_refl, ↓reduceIte, List.getElem?_nil]; iexact Hpost
  | cons item rest =>
    simp only [stackItem, zero, le_refl, ↓reduceIte, Int.toNat_zero, List.getElem?_cons_zero,
      List.eraseIdx_zero, List.tail_cons]
    iexact Hpost

/-- On a represented stack of fewer than `2 ^ 31` items, `NipN(idx)` returns
the nil error and leaves the items with item `idx` erased when that item
exists, and otherwise returns the `ErrInvalidStackOperation` error and leaves
the stack unchanged. -/
theorem wpNipN (s : Loc) (minimal : Bool) (items : List (List w8)) (idx : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"NipN"))
        (Val #idx))
    {{ (err : GoInterface), RET #err;
       match stackItem items idx with
       | some _ => ⌜err = interface.nil⌝ ∗ ownStack s minimal (items.eraseIdx (sint.Z idx).toNat)
       | none => ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpInternalNipN s minimal items idx fits $$ [$Hstack] as %so %err Hpost
  iapply HΦ
  cases stackItem items idx with
  | none =>
    dsimp only
    icases Hpost with ⟨%Herr, Hstack⟩
    iframe
    ipureintro; exact Herr.2
  | some item =>
    dsimp only
    icases Hpost with ⟨%Herr, -, Hstack⟩
    iframe
    ipureintro; exact Herr

variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]

/-- On a represented stack of fewer than `2 ^ 31` items, `PopBool` returns
`castToBool` of the top item and the nil error and leaves the rest of the
stack; on an empty stack it returns `false` and the `ErrInvalidStackOperation`
error. -/
theorem wpPopBool (s : Loc) (minimal : Bool) (items : List (List w8))
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PopBool"))
        (Val #()))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
       match items with
       | item :: rest =>
           ⌜b = _root_.BtcVerified.Script.castToBool (item.map UInt8.ofBitVec) ∧
             err = interface.nil⌝ ∗ ownStack s minimal rest
       | [] => ⌜b = false ∧ err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal [] }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPopByteArray s minimal items fits $$ [$Hstack] as %so %err Hpost
  cases items with
  | nil =>
    icases Hpost with ⟨%Herr, Hstack⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  | cons item rest =>
    icases Hpost with ⟨%Herr, #Hso, Hstack⟩
    subst Herr
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
    wp_apply wpAsBool so item DFrac.discard $$ [$Hso] as -
    iapply HΦ
    dsimp only
    iframe
    ipureintro; exact ⟨rfl, rfl⟩

variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

omit [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl] in
/-- On a nonempty represented stack of fewer than `2 ^ 31` items, `PopInt`
leaves the rest of the stack and returns `(n, nil)` with `n` signed-equal to
the value of `ScriptNum.read minimal 4` on the top item when that succeeds, and
`(0, err)` with a non-nil `err` when it fails; on an empty stack it returns
`0` and the `ErrInvalidStackOperation` error. -/
theorem wpPopInt (s : Loc) (minimal : Bool) (items : List (List w8))
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PopInt"))
        (Val #()))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
       match items with
       | item :: rest =>
           ⌜match _root_.BtcVerified.Script.ScriptNum.read minimal 4 (item.map UInt8.ofBitVec) with
             | some k => err = interface.nil ∧ sint.Z n = k
             | none => n = 0 ∧ err ≠ interface.nil⌝ ∗ ownStack s minimal rest
       | [] => ⌜n = 0 ∧ err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal [] }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPopByteArray s minimal items fits $$ [$Hstack] as %so %err Hpost
  cases items with
  | nil =>
    icases Hpost with ⟨%Herr, Hstack⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  | cons item rest =>
    icases Hpost with ⟨%Herr, #Hso, Hstack⟩
    subst Herr
    icases ownStack_elim s minimal rest $$ Hstack with
      ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, #Hitems⟩
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.MakeScriptNum) (type_args := [])]
    wp_apply wpMakeScriptNum so item DFrac.discard minimal (W64 4) ⟨by decide, by decide⟩
      $$ [$Hso] as %n %err ⟨-, %Hres⟩
    iapply HΦ
    dsimp only
    isplitr
    · ipureintro; exact Hres
    · iapply ownStack_intro
      iframe
      isplitr
      · ipureintro; exact Hlen
      · iexact Hitems
end
end Perennial
