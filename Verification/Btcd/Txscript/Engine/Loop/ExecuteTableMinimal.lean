import Txscript.Engine.Loop.ExecuteMinimal
import Txscript.Engine.Loop.TableMinimal

/-!
  # `executeOpcode` from the tables, MINIMALDATA free

  Composes `refines_executeOpcode_minimal` with
  `refines_dispatchOpcode_tableMinimal`: from `HandlerTable` and
  `HandlerTableMinimal`, `executeOpcode` is accept-only for the Lean
  `dispatch` of every token, under CONST_SCRIPTCODE off, the state
  preconditions `ExecPre`, and `DispatchCoverMinimal` of the opcode's byte on
  the state after counting. Neither the policy cover nor the handler covers
  ask for the data stack's minimal flag; the `OP_CHECKSIG(VERIFY)` covers in
  `DispatchCoverMinimal` still include `PolicyOff` (`TableMinimal.lean`).

  Checked claims:
  * `refines_executeOpcode_tableMinimal`: the statement above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState)
open _root_.BtcVerified.Script.Interpreter (countOpcode dispatch)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataPush [] txscript.v2.checkMinimalDataPush.impl]

variable {I : TokenizerRep GF} {X : ExtrasRep GF} {S : SigRep X}

/-- **`executeOpcode` is accept-only for `dispatch`, MINIMALDATA free.** From
the two tables, with CONST_SCRIPTCODE off, `ExecPre`, and
`DispatchCoverMinimal` of the byte on the state after counting:
`vm.executeOpcode(op, data)` returns nil only when the Lean `dispatch` of the
token `(v, data)` succeeds, the engine then representing its result, and
returns a non-nil error whenever the Lean `dispatch` fails. -/
theorem refines_executeOpcode_tableMinimal (T : HandlerTable I X S)
    (M : HandlerTableMinimal I X S) (v : w8)
    (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8)
    (hcs : hasFlagBit F.mode.flags flagConstScriptCode = false) (hep : ExecPre I X F s v data)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec v) s = .ok s1 →
      DispatchCoverMinimal I X S v.toNat F ctx s1 data) :
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"executeOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        HandlerPostStrict I X vm F ctx
          (dispatch ctx ⟨UInt8.ofBitVec v, toU8 data⟩ (I.offset F.tok) s) err }} :=
  refines_executeOpcode_minimal v (refines_dispatchOpcode_tableMinimal T M v) vm opp dataSl F ctx s
    name data hcs hep hpre

end

end TxscriptEngine
end Perennial
