import Txscript.Stack.Nip
import TxscriptAsBool

/-!
  # Reading an item as a Boolean or a number

  `PeekBool(idx)` and `PeekInt(idx)` are `PeekByteArray(idx)` followed by the
  conversions `PopBool` and `PopInt` use: `castToBool`, and
  `ScriptNum.read minimal 4` under the stack's `verifyMinimalData` flag. The
  stack is unchanged.

  Checked claims:
  * `PeekBool(idx)` returns `castToBool items[idx]` and the nil error when
    item `idx` exists, and `(false, stackError …)` otherwise.
  * `PeekInt(idx)` returns the decoded number and the nil error, or `0` and a
    non-nil error, as `ScriptNum.read minimal 4 items[idx]` succeeds or fails;
    for a missing item `(0, stackError …)`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]

/-- On a represented stack of fewer than `2 ^ 31` items, `PeekBool(idx)` leaves
the stack unchanged and returns `castToBool` of item `idx` and the nil error
when that item exists, and `false` and the `ErrInvalidStackOperation` error
otherwise. -/
theorem wpPeekBool (s : Loc) (minimal : Bool) (items : List (List w8)) (idx : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PeekBool"))
        (Val #idx))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ownStack s minimal items ∗
       ⌜match stackItem items idx with
         | some item => b = _root_.BtcVerified.Script.castToBool (item.map UInt8.ofBitVec) ∧
             err = interface.nil
         | none => b = false ∧ err = stackError go!"index is invalid for stack size"⌝ }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPeekByteArray s minimal items idx fits $$ [$Hstack] as %so %err ⟨Hstack, Hpost⟩
  cases stackItem items idx with
  | none =>
    dsimp only
    icases Hpost with %Herr
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  | some item =>
    dsimp only
    icases Hpost with ⟨%Herr, #Hso⟩
    subst Herr
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
    wp_apply wpAsBool so item DFrac.discard $$ [$Hso] as -
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩

variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

omit [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl] in
/-- On a represented stack of fewer than `2 ^ 31` items, `PeekInt(idx)` leaves
the stack unchanged; when item `idx` exists it returns `(n, nil)` with `n`
signed-equal to the value of `ScriptNum.read minimal 4` on it, or `(0, err)`
with a non-nil `err` when that fails; when the item is missing it returns `0`
and the `ErrInvalidStackOperation` error. -/
theorem wpPeekInt (s : Loc) (minimal : Bool) (items : List (List w8)) (idx : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PeekInt"))
        (Val #idx))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); ownStack s minimal items ∗
       ⌜match stackItem items idx with
         | some item =>
             match _root_.BtcVerified.Script.ScriptNum.read minimal 4 (item.map UInt8.ofBitVec) with
             | some k => err = interface.nil ∧ sint.Z n = k
             | none => n = 0 ∧ err ≠ interface.nil
         | none => n = 0 ∧ err = stackError go!"index is invalid for stack size"⌝ }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPeekByteArray s minimal items idx fits $$ [$Hstack] as %so %err ⟨Hstack, Hpost⟩
  cases stackItem items idx with
  | none =>
    dsimp only
    icases Hpost with %Herr
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  | some item =>
    dsimp only
    icases Hpost with ⟨%Herr, #Hso⟩
    subst Herr
    unfold ownStack
    icases Hstack with ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, #Hitems⟩
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.MakeScriptNum) (type_args := [])]
    wp_apply wpMakeScriptNum so item DFrac.discard minimal (W64 4) ⟨by decide, by decide⟩
      $$ [$Hso] as %n %err ⟨-, %Hres⟩
    iapply HΦ
    isplitl
    · iexists sl, slots
      iframe
      isplitr
      · ipureintro; exact Hlen
      · iexact Hitems
    · ipureintro; exact Hres

end
end Perennial
