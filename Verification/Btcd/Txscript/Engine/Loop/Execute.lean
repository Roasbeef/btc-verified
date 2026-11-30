import Txscript.Engine.Loop.Refines
import Txscript.Engine.Loop.CheckOrder
import Txscript.Engine.Helpers
import Txscript.Engine.Trivial

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError Token)
open _root_.BtcVerified.Script.Interpreter (countOpcode dispatch)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- The policy cover of `executeOpcode`. -/
structure ExecCover (F : EngineFrame I.State X.State) : Prop where
  /-- MINIMALDATA is off on the data stack. -/
  minimal : F.mode.dstackMinimal = false
  /-- CONST_SCRIPTCODE is off. -/
  constScriptCode : hasFlagBit F.mode.flags flagConstScriptCode = false

/-- The state preconditions of `executeOpcode`. -/
structure ExecPre (F : EngineFrame I.State X.State) (s : ExecState) (v : w8) (data : List w8) :
    Prop where
  /-- The tokenizer's position is the Lean opcode position. -/
  opcodePos : I.opcodePos F.tok = s.opcodePosition
  /-- Both stacks together hold fewer than `2 ^ 30` items. -/
  small : s.stack.length + s.altStack.length < 2 ^ 30
  /-- The byte offset fits an `int32`. -/
  offsetSmall : I.offset F.tok < 2 ^ 31
  /-- The opcode position fits an `int32`. -/
  positionSmall : s.opcodePosition < 2 ^ 31
  /-- The opcode count is far below the `int` limit. -/
  opCountSmall : s.opCount < 2 ^ 62
  /-- An opcode above `OP_16` carries no data. -/
  countedNoData : CountedNoData v (toU8 data)

variable {I X}

theorem refines_executeOpcode {pre : StepPre I X} (v : w8) (D : DispatchRefines I X pre v)
    (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (name : GoString) (data : List w8)
    (hcov : ExecCover I X F) (hep : ExecPre I X F s v data)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec v) s = .ok s1 → pre F ctx s1 data) :
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp v name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"executeOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (dispatch ctx ⟨UInt8.ofBitVec v, toU8 data⟩ (I.offset F.tok) s) err }} := by
  wp_start as ⟨He, #Hop, #Hd⟩
  sorry

end

end TxscriptEngine
end Perennial
