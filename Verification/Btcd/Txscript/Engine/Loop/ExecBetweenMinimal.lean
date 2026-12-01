import Txscript.Engine.Loop.ExecBetween
import Txscript.Engine.Loop.ExecLoopStateMinimal

/-!
  # The engine between two scripts, MINIMALDATA free

  `NextOK`, `Between` and `ownBetween` of `ExecBetween.lean`, restated in the
  namespace `Exec.Minimal` over the `StageRel` of `ExecLoopStateMinimal.lean`
  (MINIMALDATA free). The definitions are otherwise unchanged; the
  `ownExtras_*` lemmas of `ExecBetween.lean` apply as they are.

  Checked claims: none; this module fixes predicates.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable)
open _root_.BtcLean.Script (Context ExecState SpendContext)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements extrasChecker)


/-- The facts of the next stage (module header). -/
structure NextOK [GooseExts] (P : SpendParams) (sc : SpendContext) (m : EngineMode)
    (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8)) (items : List (List w8))
    (k : Nat) (stage : Stage) (ctx : Context) (script : List UInt8)
    (stInit : List (List UInt8)) (wInit : Int) : Prop where
  /-- The next script. -/
  scriptAt : BL[k]? = some script
  /-- The context runs it. -/
  ctxScript : ctx.script = script
  /-- It is not empty. -/
  nonempty : script ≠ []
  /-- The engine's Lean state is the stage's initial state, up to the code
  separator `Step` resets. -/
  stack : s.stack = stInit
  alt : s.altStack = []
  cond : s.conditions = []
  ops : s.opCount = 0
  weight : m.taprootCtx ≠ null → s.validationWeight = wInit
  /-- With a taproot context no code separator is recorded. -/
  codeSep : m.taprootCtx ≠ null → s.codeSeparator = none
  /-- The stage's facts. -/
  rel : StageRel P stage (nextFrame m ex k script) ctx BL stInit wInit
  /-- The verdict is the stage's continuation of the run of its script. -/
  verdict : P.verdict = stage.cont P (run ctx script (ExecState.initial stInit wInit))
  /-- The initial state satisfies `StepInv`. -/
  stackSize : stInit.length + 4 ≤ 2 ^ 30
  /-- The initial weight satisfies `StepInv`. -/
  budget : -2 ^ 31 + 50 ≤ wInit
  /-- The script is short. -/
  scriptShort : script.length < 2 ^ 31
  /-- The script tokenizes. -/
  tokenizes : (_root_.BtcLean.Script.Token.tokenize script).isSome = true
  /-- The context's flags are the mode's. -/
  flags : ctx.flags = flagsOf m.flags
  /-- The context's signature version is the next mode's. -/
  sigVersion : ctx.sigVersion = (nextFrame m ex k script).mode.sigVersion
  /-- The data stack's minimal-data flag is the flag word's. -/
  dmin : m.dstackMinimal = hasFlagBit m.flags flagMinimalData
  /-- The extras implement the context's checker. -/
  checker : extrasChecker sc ex ctx.checker
  /-- The saved stack. -/
  saved : SavedRel P stage items

/-- The pure facts between two scripts (module header). -/
def Between [GooseExts] (P : SpendParams) (sc : SpendContext) (m : EngineMode)
    (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8)) (items : List (List w8)) :
    Prop :=
  0 ≤ sint.Z m.scriptIdx ∧ (sint.Z m.scriptIdx).toNat ≤ BL.length ∧ BL.length ≤ 4 ∧
    (BL.length ≤ skipIdx BL (sint.Z m.scriptIdx).toNat →
      P.verdict = checkErrorB
        (cleanMode { m with scriptIdx := W64 (skipIdx BL (sint.Z m.scriptIdx).toNat) })
        (W64 BL.length) ex.mustSucceed true s.stack ∧ s.stack.length < 2 ^ 31) ∧
    (skipIdx BL (sint.Z m.scriptIdx).toNat < BL.length →
      ∃ stage ctx script stInit wInit,
        NextOK P sc m ex s BL items (skipIdx BL (sint.Z m.scriptIdx).toNat) stage ctx script
          stInit wInit)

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

/-- **The engine between two scripts** (module header). -/
noncomputable def ownBetween (P : SpendParams) (sc : SpendContext) (vm tbl : Loc)
    (m : EngineMode) (j : w64) (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8))
    (items : List (List w8)) : IProp GF :=
  iprop(ownEngineAt sc vm m j ex s ∗ ownSliceCap GoSlice ex.sig.scripts (DFrac.own 1) ∗
    ownScripts ex.sig.scriptList BL ∗ ownElements ex.saved items ∗ isOpcodeTable tbl ∗
    ⌜tokenizerRef vm ≠ null ∧ Between P sc m ex s BL items⌝)


end

end Minimal
end Exec
end TxscriptEngine
end Perennial
