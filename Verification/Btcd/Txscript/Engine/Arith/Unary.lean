import Txscript.Engine.Numeric

/-!
  # Unary numeric handlers

  Test.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute unary binary readNumber)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

theorem stackHandler_opcode1Sub [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcode1Sub (unaryStack (· - 1)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
    | none =>
      rw [hread] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_readNumber hread
      have hsum : sint.Z (n - W64 1) = k - 1 := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (n - W64 1)
        (by rw [hsum]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hsum] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode1Sub` refines `OP_1SUB` with MINIMALDATA off. -/
theorem refines_opcode1Sub [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcode1Sub
      (· = W8 0x8c) :=
  refines_of_stackHandler I X stackHandler_opcode1Sub
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

end
end TxscriptEngine
end Perennial
