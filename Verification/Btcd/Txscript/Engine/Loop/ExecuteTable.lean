import Txscript.Engine.Loop.Execute
import Txscript.Engine.Loop.Table

/-!
  # `executeOpcode` from the handler table

  Composes `refines_executeOpcode` with `refines_dispatchOpcode_table`: from
  the handler table, `executeOpcode` refines the Lean `dispatch` of every
  token, under the policy cover `ExecCover`, the state preconditions
  `ExecPre`, and the handler cover `DispatchCover` of the opcode's byte on
  the state after counting.

  Checked claims:
  * `refines_executeOpcode_table`: the statement above.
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

variable {I : TokenizerRep GF} {X : ExtrasRep GF} {S : SigRep X}

/-- **`executeOpcode` refines `dispatch`.** From the handler table, with
MINIMALDATA and CONST_SCRIPTCODE off, `ExecPre`, and the handler cover of the
byte on the state after counting: `vm.executeOpcode(op, data)` returns nil
exactly when the Lean `dispatch` of the token `(v, data)` succeeds, and the
engine then represents its result; otherwise it returns a non-nil error. -/
theorem refines_executeOpcode_table (T : HandlerTable I X S) (v : w8)
    (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8)
    (hcov : ExecCover I X F) (hep : ExecPre I X F s v data)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec v) s = .ok s1 →
      DispatchCover I X S v.toNat F ctx s1 data) :
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"executeOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (dispatch ctx ⟨UInt8.ofBitVec v, toU8 data⟩ (I.offset F.tok) s) err }} :=
  refines_executeOpcode v (refines_dispatchOpcode_table T v) vm opp dataSl F ctx s name data
    hcov hep hpre

end

end TxscriptEngine
end Perennial
