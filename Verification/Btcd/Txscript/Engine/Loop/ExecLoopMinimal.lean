import Txscript.Engine.Loop.ExecLoop
import Txscript.Engine.Loop.ExecLoopStateMinimal

/-!
  # What `Execute` reads before `execute`, MINIMALDATA free

  `ownReady` of `ExecLoop.lean` over the loop state of
  `ExecLoopStateMinimal.lean`, in the namespace `Exec.Minimal`.

  Checked claims: none; this module fixes a predicate.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable LittleEndianUint16Spec
  LittleEndianUint32Spec)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch step checkStackSize run)

attribute [-instance] go.SliceSemantics.composite_literal_slice

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements)


section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.StepInfo.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]


/-- What `Execute` reads before `execute` (module header): the `version`
field at 0 and a `nil` `stepCallback`, and the loop state once both are
given back. -/
noncomputable def ownReady (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) : IProp GF :=
  iprop(structFieldRef txscript.v2.Engine go!"version" vm ↦ W16 0 ∗
    structFieldRef txscript.v2.Engine go!"stepCallback" vm ↦ func.nil ∗
    (structFieldRef txscript.v2.Engine go!"version" vm ↦ W16 0 -∗
      structFieldRef txscript.v2.Engine go!"stepCallback" vm ↦ func.nil -∗
      LoopState P sc vm tbl))


end

end Minimal
end Exec
end TxscriptEngine
end Perennial
