import Txscript.Stack.Pop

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

attribute [-instance] go.SliceSemantics.composite_literal_slice

omit [SliceInt32Semantics] in
theorem wpPickN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PickN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       match stackItem items n with
       | some item => ⌜err = interface.nil⌝ ∗ ownStack s minimal (item :: items)
       | none => ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPeekByteArray s minimal items n fits $$ [$Hstack] as %so %err ⟨Hstack, Hpost⟩
  cases stackItem items n with
  | none =>
    dsimp only
    icases Hpost with %Herr
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl
  | some item =>
    dsimp only
    icases Hpost with ⟨%Herr, #Hso⟩
    subst Herr
    wp_auto
    wp_apply wpPushByteArray s minimal items so item $$ [$Hstack $Hso] as Hstack
    iapply HΦ
    iframe
    ipureintro; rfl

theorem wpRollN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"RollN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       match stackItem items n with
       | some item => ⌜err = interface.nil⌝ ∗
           ownStack s minimal (item :: items.eraseIdx (sint.Z n).toNat)
       | none => ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpInternalNipN s minimal items n fits $$ [$Hstack] as %so %err Hpost
  cases stackItem items n with
  | none =>
    dsimp only
    icases Hpost with ⟨%Herr, Hstack⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl
  | some item =>
    dsimp only
    icases Hpost with ⟨%Herr, #Hso, Hstack⟩
    subst Herr
    wp_auto
    wp_apply wpPushByteArray s minimal _ so item $$ [$Hstack $Hso] as Hstack
    iapply HΦ
    iframe
    ipureintro; rfl

theorem wpTuck (s : Loc) (minimal : Bool) (items : List (List w8))
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"Tuck"))
        (Val #()))
    {{ (err : GoInterface), RET #err;
       match items with
       | a :: b :: rest => ⌜err = interface.nil⌝ ∗ ownStack s minimal (a :: b :: a :: rest)
       | _ => ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal [] }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpPopByteArray s minimal items fits $$ [$Hstack] as %so2 %err Hpost
  cases items with
  | nil =>
    icases Hpost with ⟨%Herr, Hstack⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl
  | cons a rest =>
    icases Hpost with ⟨%Herr, #Hso2, Hstack⟩
    subst Herr
    wp_auto
    wp_apply wpPopByteArray s minimal rest (by simp at fits; omega) $$ [$Hstack]
      as %so1 %err Hpost
    cases rest with
    | nil =>
      icases Hpost with ⟨%Herr, Hstack⟩
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; rfl
    | cons b rest =>
      icases Hpost with ⟨%Herr, #Hso1, Hstack⟩
      subst Herr
      wp_auto
      wp_apply wpPushByteArray s minimal rest so2 a $$ [$Hstack $Hso2] as Hstack
      wp_apply wpPushByteArray s minimal _ so1 b $$ [$Hstack $Hso1] as Hstack
      wp_apply wpPushByteArray s minimal _ so2 a $$ [$Hstack $Hso2] as Hstack
      iapply HΦ
      dsimp only
      iframe
      ipureintro; rfl

end
end Perennial
