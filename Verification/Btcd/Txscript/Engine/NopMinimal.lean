import Txscript.Engine.Trivial
import Txscript.Engine.HandlerMinimal

/-!
  # The NOP handler with DISCOURAGE_UPGRADABLE_NOPS free

  `refines_opcodeNop` (`Trivial.lean`) assumes the
  `ScriptDiscourageUpgradableNops` policy bit clear. With the bit set, the
  fork's `opcodeNop` returns `ErrDiscourageUpgradableNOPs` on `OP_NOP1` and
  `OP_NOP4` to `OP_NOP10` and otherwise does nothing, while the Lean rule
  treats every NOP as a success: the bit only adds failures. The statement
  with the bit free is therefore accept-only (`HandlerRefinesStrict`).

  Checked claims:
  * `refines_opcodeNop_strict`: `opcodeNop` is accept-only for `OP_NOP` and
    the upgradable NOPs for every flag word.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- `opcodeNop` is accept-only for `OP_NOP` and the upgradable NOPs for every
flag word: it returns nil with the state unchanged, as the rule's success,
or, with `ScriptDiscourageUpgradableNops` set on an upgradable NOP, a non-nil
error. -/
theorem refines_opcodeNop_strict [txscript.v2.opcode.TypeAssumptions]
    [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
    [FuncUnfold txscript.v2.opcodeNop [] txscript.v2.opcodeNop.impl] :
    HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeNop
      (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .nop ∨
        Opcode.ofByte (UInt8.ofBitVec v) = .upgradableNop) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  have hexec := runOpcode_of_not_conditional hpre.reachable
    (by rcases hv with h | h <;> rw [h] <;> rfl)
  have hok : runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s =
      .ok s := by
    rw [runOpcode_of_executing hexec]; rcases hv with h | h <;> rw [h] <;> rfl
  rw [hok]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hm⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  -- The `switch` tests the byte against the eight upgradable NOPs one by one.
  repeat' wp_if_destruct
  all_goals first
    | (simp only [txscript.v2.ScriptDiscourageUpgradableNops]
       wp_apply wpHasFlag vm F.mode.flags (W32 4) $$ [$Hf] as Hf
       cases hd : hasFlagBit F.mode.flags (W32 4)
       · wp_auto
         iapply HΦ
         rw [handlerPostStrict_ok]
         ileft
         isplitr
         · ipureintro; rfl
         · iapply Hclose
           iframe
       · wp_auto
         wp_apply wpScriptError
         iapply HΦ
         rw [handlerPostStrict_ok]
         iright
         isplitr
         · ipureintro; exact scriptErrorValue_ne_nil _ _
         · iexists s
           iapply Hclose
           iframe)
    | (iapply HΦ
       rw [handlerPostStrict_ok]
       ileft
       isplitr
       · ipureintro; rfl
       · iapply Hclose
         iframe)

end

end TxscriptEngine
end Perennial
