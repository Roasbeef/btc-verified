import Txscript.Engine.Sig.Go.CheckSigAddRefines

/-!
  # `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` in tapscripts

  BIP342 disables the two multisig opcodes in tapscript. The fork's
  `opcodeCheckMultiSig` (`opcode.go`, commit `bfb9708`) tests
  `vm.taprootCtx != nil` first and returns `ErrTapscriptCheckMultisig`;
  `opcodeCheckMultiSigVerify` returns that error unchanged. The Lean rule's
  `checkMultiSig` fails with `tapscriptCheckMultiSig` when the context's
  signature version is `tapscript`, which `FrameRel` ties to a non-nil taproot
  context. So both sides fail, and the engine is left as it was.

  The statements are plain `HandlerRefines` with the cover "a taproot context
  is set"; no extras view, dependency or contract is needed.

  Checked claims:
  * `wpOpcodeCheckMultiSig_tapscript`: with a taproot context,
    `opcodeCheckMultiSig` returns a non-nil error and changes nothing.
  * `refines_opcodeCheckMultiSig_tapscript`,
    `refines_opcodeCheckMultiSigVerify_tapscript`: with a taproot context the
    Go handlers and the rule both fail on `0xae` and `0xaf`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open _root_.BtcVerified.Script (Context ExecState Opcode)
open _root_.BtcVerified.Script.Interpreter (execute)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- With a non-nil taproot context, `opcodeCheckMultiSig` returns a non-nil
error (`ErrTapscriptCheckMultisig`) and leaves the taproot context field
unchanged. -/
theorem wpOpcodeCheckMultiSig_tapscript
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    (vm opp : Loc) (dataSl : GoSlice) (tc : Loc) (htc : tc ≠ null) :
    {{ (structFieldRef txscript.v2.Engine go!"taprootCtx" vm ↦ tc : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckMultiSig [])) (Val #opp))
        (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗
        structFieldRef txscript.v2.Engine go!"taprootCtx" vm ↦ tc }} := by
  wp_start as Htap
  wp_auto
  rw [decide_eq_false htc]
  wp_auto
  wp_apply wpScriptError
  iapply HΦ
  iframe
  ipureintro; exact scriptErrorValue_ne_nil _ _

/-- **`OP_CHECKMULTISIG` in tapscripts.** With a taproot context,
`opcodeCheckMultiSig` fails, as the Lean rule fails on `0xae` in tapscript: it
refines the rule for every represented engine with a taproot context. -/
theorem refines_opcodeCheckMultiSig_tapscript
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl] :
    HandlerRefines I X (fun F _ => F.mode.taprootCtx ≠ null) txscript.v2.opcodeCheckMultiSig
      (· = W8 0xae) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xae)) = .checkMultiSig false by decide]
  simp only [execute]
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  have ht : ctx.sigVersion = .tapscript := by
    rw [Hrel.sigVersion, EngineMode.sigVersion_eq_tapscript_iff]
    exact hcov
  have hrule : _root_.BtcVerified.Script.Interpreter.checkMultiSig ctx false s =
      .error .tapscriptCheckMultiSig := by
    unfold _root_.BtcVerified.Script.Interpreter.checkMultiSig
    simp only [ht, ↓reduceIte]
  rw [hrule]
  icases ownMode_tapFields vm F.mode $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  wp_apply wpOpcodeCheckMultiSig_tapscript vm opp dataSl _ hcov $$ [$Htap]
    as %err ⟨%Hne, Htap⟩
  iapply HΦ
  rw [handlerPost_error]
  isplitr
  · ipureintro; exact Hne
  iexists s
  iapply Hclose
  iapply Hmc $$ Hf Hwp Hwv Htap Hsi

/-- **`OP_CHECKMULTISIGVERIFY` in tapscripts.** With a taproot context,
`opcodeCheckMultiSigVerify` returns the error of `opcodeCheckMultiSig`, as the
Lean rule fails on `0xaf` in tapscript: it refines the rule for every
represented engine with a taproot context. -/
theorem refines_opcodeCheckMultiSigVerify_tapscript
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckMultiSigVerify []
      txscript.v2.opcodeCheckMultiSigVerify.impl] :
    HandlerRefines I X (fun F _ => F.mode.taprootCtx ≠ null)
      txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xaf)) = .checkMultiSig true by decide]
  simp only [execute]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  have ht : ctx.sigVersion = .tapscript := by
    rw [Hrel.sigVersion, EngineMode.sigVersion_eq_tapscript_iff]
    exact hcov
  have hrule : _root_.BtcVerified.Script.Interpreter.checkMultiSig ctx true s =
      .error .tapscriptCheckMultiSig := by
    unfold _root_.BtcVerified.Script.Interpreter.checkMultiSig
    simp only [ht, ↓reduceIte]
  rw [hrule]
  icases ownMode_tapFields vm F.mode $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  wp_auto
  wp_apply wpOpcodeCheckMultiSig_tapscript vm opp dataSl _ hcov $$ [$Htap]
    as %err ⟨%Hne, Htap⟩
  cases err
  all_goals first | exact absurd rfl Hne | skip
  wp_auto
  iapply HΦ
  rw [handlerPost_error]
  isplitr
  · ipureintro; exact Hne
  iexists s
  iapply Hclose
  iapply Hmc $$ Hf Hwp Hwv Htap Hsi

end

end Sig
end TxscriptEngine
end Perennial
