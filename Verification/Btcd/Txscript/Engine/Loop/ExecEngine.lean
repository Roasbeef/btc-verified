import Txscript.Engine.Loop.ExecStage
import Txscript.Engine.Loop.ExecCheckError
import Txscript.Engine.Setup.NewEngineFullFrame
import Txscript.Engine.Setup.WitnessStack
import Txscript.Engine.Setup.WitnessProgramStack

/-!
  # The engine between scripts

  Between two scripts `Step` changes fields `ownEngine` keeps fixed for an
  opcode handler: the script index, the `scripts` slice (P2SH and witness
  scripts are appended), `savedFirstStack`, the tokenizer, and, in
  `verifyWitnessProgram`, the taproot context. This module names the pieces
  of the engine in that state.

  * `ownScripts SL BL`: the elements `SL` of `scripts` hold the bytes `BL`,
    read-only.
  * `ownEngineAt sc vm m j ex s`: the pieces of `ownEngine` for the mode `m`
    and Lean state `s`, with any tokenizer, and the concrete extras for the
    mode with script index `j` (the extras' signature view names
    `scripts[j]`; `j` is the running script, which while `Step` moves on may
    lag the script index by one).

  Checked claims: none; this module fixes predicates.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable)
open _root_.BtcVerified.Script (Context ExecState SpendContext SignatureChecker)
open _root_.BtcVerified.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasChecker)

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
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]

/-- The elements `SL` of `scripts` hold the script bytes `BL`, read-only. -/
noncomputable def ownScripts (SL : List GoSlice) (BL : List (List UInt8)) : IProp GF :=
  iprop(⌜SL.length = BL.length⌝ ∗ [∗list] x ∈ SL.zip BL, x.1 ↦*□ ofU8 x.2)

instance ownScripts_persistent (SL : List GoSlice) (BL : List (List UInt8)) :
    Persistent (ownScripts (GF := GF) SL BL) := by
  unfold ownScripts; infer_instance

/-- The engine's pieces (module header) for mode `m` and Lean state `s`, any
tokenizer, and the concrete extras of the spend `sc` for the mode with script
index `j`. -/
noncomputable def ownEngineAt (sc : SpendContext) (vm : Loc) (m : EngineMode) (j : w64)
    (ex : ExtrasState) (s : ExecState) : IProp GF :=
  iprop(ownMode vm m ∗ ownDStack vm m s.stack ∗ ownAStack vm m s.altStack ∗
    ownCondStack vm s.conditions ∗ ownNumOps vm s.opCount ∗
    ownCodeSep vm m s.codeSeparator ∗ ownTapBudget m s.validationWeight ∗
    (∃ tst, ownTokenizer (tokenizerRef vm) tst) ∗
    ownExtras GF sc vm { m with scriptIdx := j } ex)

end

end Exec
end TxscriptEngine
end Perennial
