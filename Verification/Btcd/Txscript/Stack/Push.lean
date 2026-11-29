import Txscript.Stack.Peek
import BtcVerified.Script.Interpreter.Operations

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- The bytes `fromBool` returns: `[0x01]` for true, none for false. -/
def boolBytes (b : Bool) : List w8 := if b then [W8 1] else []

/-- As interpreter bytes, `boolBytes` is the interpreter's `encodeBool`. -/
theorem boolBytes_map (b : Bool) :
    (boolBytes b).map UInt8.ofBitVec = _root_.BtcVerified.Script.Interpreter.encodeBool b := by
  cases b <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]

attribute [-instance] go.SliceSemantics.composite_literal_slice

theorem wpFromBool (b : Bool) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.fromBool [])) (Val #b))
    {{ (sl : GoSlice), RET #sl; sl ↦*□ boolBytes b }} := by
  wp_start as -
  cases b <;> simp only [boolBytes, Bool.false_eq_true, ↓reduceIte]
  · wp_auto
    iapply HΦ
    iapply ownSlice_nil
  · wp_auto
    wp_apply wp_slice_literal [W8 1]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    imod ownSlice_persist $$ Hsingle with #Hsingle
    wp_auto
    iapply HΦ
    iexact Hsingle

theorem wpPushBool (s : Loc) (minimal : Bool) (items : List (List w8)) (b : Bool) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PushBool"))
        (Val #b))
    {{ RET #(); ownStack s minimal (boolBytes b :: items) }} := by
  wp_start as Hstack
  wp_auto
  wp_apply wpFromBool b as %sl #Hsl
  wp_apply wpPushByteArray s minimal items sl (boolBytes b) $$ [$Hstack $Hsl] as Hstack
  iapply HΦ $$ Hstack

end
end Perennial
