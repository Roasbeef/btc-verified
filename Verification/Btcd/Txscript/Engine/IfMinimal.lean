import Txscript.Engine.If
import Txscript.Engine.HandlerMinimal

/-!
  # `OP_IF` and `OP_NOTIF` with MINIMALIF free

  `refines_opcodeIf` and `refines_opcodeNotIf` (`If.lean`) assume that btcd's
  MINIMALIF test in `popIfBool` is applied exactly where the Lean rule's is
  (`IfModeAgrees`: under a taproot context). The test only adds failures,
  and the policy bit MINIMALIF extends it to witness v0 scripts. With
  `IfModeWeak` (the test applies at least under a taproot context, and the
  policy bit is free) the handlers are accept-only
  (`HandlerRefinesStrict`): a nil error comes with the rule's state, and a
  rule failure with a non-nil error.

  Checked claims:
  * `refines_opcodeIf_strict`, `refines_opcodeNotIf_strict`: `OP_IF`
    (`0x63`) and `OP_NOTIF` (`0x64`) are accept-only under `IfModeWeak`.
  * `IfModeAgrees.weak`: `IfModeAgrees` implies `IfModeWeak`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError castToBool)
open _root_.BtcLean.Script.Interpreter (execute conditional)

namespace TxscriptEngine

/-- The MINIMALIF test applies at least under a taproot context. -/
def IfModeWeak [GooseExts] (m : EngineMode) : Prop := m.taprootCtx ≠ null → MinimalIfStrict m

/-- `IfModeAgrees` implies `IfModeWeak`. -/
theorem IfModeAgrees.weak [GooseExts] {m : EngineMode} (h : IfModeAgrees m) : IfModeWeak m :=
  h.mpr

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions]

variable [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `opcodeIf` is accept-only for `OP_IF` in executing and skipped branches
whenever the MINIMALIF test applies at least under a taproot context
(`IfModeWeak`). -/
theorem refines_opcodeIf_strict [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
    [FuncUnfold txscript.v2.opcodeIf [] txscript.v2.opcodeIf.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => IfModeWeak F.mode) txscript.v2.opcodeIf (· = W8 0x63) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x63)) = .opIf false by decide]
  have hsmall := hpre.small
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_condStack I X vm F ctx s $$ Heng with ⟨Hm, Hd, Hc, %Hrel, Hclose⟩
  wp_auto
  wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
  unfold runOpcode
  by_cases hex : s.conditions.all id = true
  · rw [hex]
    simp only [ite_true, execute]
    wp_auto
    wp_apply wpPopIfBool vm F.mode (s.stack.map ofU8) (by simp only [List.length_map]; omega)
      $$ [$Hm $Hd] as %b %err ⟨Hm, Hpost⟩
    unfold conditional
    cases hst : s.stack with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Herr, Hd⟩
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      simp only [↓reduceIte]
      rw [handlerPostStrict_error]
      isplitr
      · ipureintro; exact Herr
      · iexists { s with stack := [], conditions := s.conditions }
        ispecialize Hclose $$ %([] : List (List UInt8)) %s.conditions
        iapply Hclose $$ [$Hm] [Hd] [$Hc]
        iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨Hd, %Hres⟩
      have htap : ctx.sigVersion = .tapscript → MinimalIfStrict F.mode := by
        rw [Hrel.sigVersion, EngineMode.sigVersion_eq_tapscript_iff]; exact hcov
      have hbytes : (x ≠ [] ∧ x ≠ [1]) ↔ (ofU8 x ≠ [] ∧ ofU8 x ≠ [W8 1]) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (ofU8_injective (by rw [h]; rfl)),
            fun h => h2 (ofU8_injective (by rw [h]; rfl))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
      rcases Hres with ⟨⟨hstrict, hx⟩, Herr⟩ | ⟨hns, rfl, rfl⟩
      · cases err
        all_goals first | exact absurd rfl Herr | skip
        wp_auto
        iapply HΦ
        iapply handlerPostStrict_of_error
        isplitr
        · ipureintro; exact Herr
        · iexists { s with stack := rest, conditions := s.conditions }
          ispecialize Hclose $$ %rest %s.conditions
          iapply Hclose $$ [$Hm] [Hd] [$Hc]
          iExactEq Hd; rfl
      · have hlean : ¬ (ctx.sigVersion = .tapscript ∧ x ≠ [] ∧ x ≠ [1]) := by
          rintro ⟨h1, h2⟩; exact hns ⟨htap h1, hbytes.mp h2⟩
        simp only [hlean, ↓reduceIte]
        simp only [Bool.false_eq_true, ite_false, toU8_ofU8]
        wp_auto
        by_cases hb : castToBool x = true
        · rw [hb]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 1]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 1] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          rw [handlerPostStrict_ok]
          ileft
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(true :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 1]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex true
        · rw [Bool.not_eq_true] at hb
          rw [hb]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 0]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 0] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          rw [handlerPostStrict_ok]
          ileft
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(false :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 0]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex false
  · rw [Bool.not_eq_true] at hex
    rw [hex]
    simp only [Bool.false_eq_true, ite_false]
    unfold conditional
    simp only [Opcode.isConditional, ite_true]
    wp_auto
    unfold ownCondStack
    icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
    wp_auto
    wp_apply wp_slice_literal [W64 2]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 2] (DFrac.own 1)
      $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [handlerPostStrict_ok]
    ileft
    isplitr
    · ipureintro; rfl
    · ispecialize Hclose $$ %s.stack %(false :: s.conditions)
      iapply Hclose $$ [$Hm] [Hd]
      · iExactEq Hd; rfl
      iexists grown, gs ++ [W64 2]
      iframe
      ipureintro
      simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      exact CondRel.push_skip Hcr hex


attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `opcodeNotIf` is accept-only for `OP_NOTIF` in executing and skipped branches
whenever the MINIMALIF test applies at least under a taproot context
(`IfModeWeak`). -/
theorem refines_opcodeNotIf_strict [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
    [FuncUnfold txscript.v2.opcodeNotIf [] txscript.v2.opcodeNotIf.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => IfModeWeak F.mode) txscript.v2.opcodeNotIf
      (· = W8 0x64) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x64)) = .opIf true by decide]
  have hsmall := hpre.small
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_condStack I X vm F ctx s $$ Heng with ⟨Hm, Hd, Hc, %Hrel, Hclose⟩
  wp_auto
  wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
  unfold runOpcode
  by_cases hex : s.conditions.all id = true
  · rw [hex]
    simp only [ite_true, execute]
    wp_auto
    wp_apply wpPopIfBool vm F.mode (s.stack.map ofU8) (by simp only [List.length_map]; omega)
      $$ [$Hm $Hd] as %b %err ⟨Hm, Hpost⟩
    unfold conditional
    cases hst : s.stack with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Herr, Hd⟩
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      simp only [↓reduceIte]
      rw [handlerPostStrict_error]
      isplitr
      · ipureintro; exact Herr
      · iexists { s with stack := [], conditions := s.conditions }
        ispecialize Hclose $$ %([] : List (List UInt8)) %s.conditions
        iapply Hclose $$ [$Hm] [Hd] [$Hc]
        iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨Hd, %Hres⟩
      have htap : ctx.sigVersion = .tapscript → MinimalIfStrict F.mode := by
        rw [Hrel.sigVersion, EngineMode.sigVersion_eq_tapscript_iff]; exact hcov
      have hbytes : (x ≠ [] ∧ x ≠ [1]) ↔ (ofU8 x ≠ [] ∧ ofU8 x ≠ [W8 1]) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (ofU8_injective (by rw [h]; rfl)),
            fun h => h2 (ofU8_injective (by rw [h]; rfl))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
      rcases Hres with ⟨⟨hstrict, hx⟩, Herr⟩ | ⟨hns, rfl, rfl⟩
      · cases err
        all_goals first | exact absurd rfl Herr | skip
        wp_auto
        iapply HΦ
        iapply handlerPostStrict_of_error
        isplitr
        · ipureintro; exact Herr
        · iexists { s with stack := rest, conditions := s.conditions }
          ispecialize Hclose $$ %rest %s.conditions
          iapply Hclose $$ [$Hm] [Hd] [$Hc]
          iExactEq Hd; rfl
      · have hlean : ¬ (ctx.sigVersion = .tapscript ∧ x ≠ [] ∧ x ≠ [1]) := by
          rintro ⟨h1, h2⟩; exact hns ⟨htap h1, hbytes.mp h2⟩
        simp only [hlean, ↓reduceIte]
        simp only [toU8_ofU8]
        wp_auto
        by_cases hb : castToBool x = true
        · rw [hb]
          simp only [Bool.not_true]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 0]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 0] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          rw [handlerPostStrict_ok]
          ileft
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(false :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 0]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex false
        · rw [Bool.not_eq_true] at hb
          rw [hb]
          simp only [Bool.not_false]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 1]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 1] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          rw [handlerPostStrict_ok]
          ileft
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(true :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 1]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex true
  · rw [Bool.not_eq_true] at hex
    rw [hex]
    simp only [Bool.false_eq_true, ite_false]
    unfold conditional
    simp only [Opcode.isConditional, ite_true]
    wp_auto
    unfold ownCondStack
    icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
    wp_auto
    wp_apply wp_slice_literal [W64 2]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 2] (DFrac.own 1)
      $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [handlerPostStrict_ok]
    ileft
    isplitr
    · ipureintro; rfl
    · ispecialize Hclose $$ %s.stack %(false :: s.conditions)
      iapply Hclose $$ [$Hm] [Hd]
      · iExactEq Hd; rfl
      iexists grown, gs ++ [W64 2]
      iframe
      ipureintro
      simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      exact CondRel.push_skip Hcr hex


end

end TxscriptEngine
end Perennial
