import Txscript.Engine.Loop.ExecStage
import Txscript.Engine.Loop.ExecCheckError
import Txscript.Engine.Setup.NewEngineFullFrame
import Txscript.Engine.Setup.WitnessStack

/-!
  # The engine between scripts, and the `verifyWitnessProgram` hypothesis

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

  `WitnessOutcome` and `WitnessProgramSpec` state what this development
  assumes of `vm.verifyWitnessProgram(witness)`, whose proof is separate. On a
  non-nil error the rule's `verifyWitnessProgram` fails. On nil the engine is
  in one of three states: a witness script appended to `scripts` with the
  data stack, taproot context and budget the rule starts it with
  (`WitnessOutcome.run`); a taproot context with `mustSucceed` set and the
  rule's verdict a success (`success`); or no script appended, no taproot
  context, the rule's verdict a success, and a data stack whose top is true
  when the stack before was (`final`).

  Checked claims: none; this module fixes predicates and states a
  hypothesis.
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

/-- The witness outcome (module header) of `verifyWitnessProgram` for the
mode `m` before the call (script index already advanced), data stack `st`
before the call, script bytes `BL`, the rule's verdict `ok` of
`verifyWitnessProgram`, and the state after: mode `m'`, extras index `j`,
extras `ex'`, Lean state `s'`, script bytes `BL'`. -/
inductive WitnessOutcome [GooseExts] (sc : SpendContext) (m : EngineMode)
    (st : List (List UInt8)) (BL : List (List UInt8)) (ok : Bool)
    (m' : EngineMode) (j : w64) (ex' : ExtrasState) (s' : ExecState)
    (BL' : List (List UInt8)) : Prop
  /-- A witness script runs next, from the state the rule starts it in. -/
  | run (script : List UInt8) (c : SignatureChecker)
      (hBL : BL' = BL ++ [script]) (hj : j = m.scriptIdx)
      (htok : (_root_.BtcVerified.Script.Token.tokenize script).isSome = true)
      (hlen : script.length ≤ 10000)
      (hchk : extrasChecker sc ex' c)
      (hver : m'.sigVersion ≠ .base)
      (hok : ok = finishClean (run ⟨flagsOf m.flags, m'.sigVersion, c, script⟩ script
        (ExecState.initial s'.stack s'.validationWeight)))
      (hinit : s' = ExecState.initial s'.stack s'.validationWeight)
      (hmust : m'.taprootCtx ≠ null → ex'.mustSucceed = false)
      (hsize : s'.stack.length ≤ 1000)
      (hweight : -2 ^ 31 + 50 ≤ s'.validationWeight)
  /-- The spend succeeds without running a script (a taproot context with
  `mustSucceed`). -/
  | success (hBL : BL' = BL) (hj : j = m.scriptIdx - 1) (htap : m'.taprootCtx ≠ null)
      (hmust : ex'.mustSucceed = true) (hok : ok = true)
  /-- No script runs; the final check applies to the stack left. -/
  | final (hBL : BL' = BL) (hj : j = m.scriptIdx - 1) (htap : m'.taprootCtx = null)
      (hok : ok = true) (hv0 : ¬ m'.witnessActive (W64 0))
      (htop : topTrue st = true → topTrue s'.stack = true)

/-- The rule's verdict of `verifyWitnessProgram` for the program `(v, p)`
recorded by the engine in mode `m` (P2SH-wrapped exactly under the P2SH
bit). -/
def witnessOk [GooseExts] (sc : SpendContext) (m : EngineMode) (v : Nat) (p : List UInt8) :
    Bool :=
  okB (_root_.BtcVerified.Script.verifyWitnessProgram (flagsOf m.flags) sc
    (sc.tx.inputWitness sc.index) v p m.bip16)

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

/-- **The `verifyWitnessProgram` hypothesis** (module header). For the
engine of the spend `sc` after `Step` has advanced the script index past the
script that recorded the program `(v, p)` (no taproot context yet, the
extras still at the previous index), and the input's witness `w` held by
`witSl`: `vm.verifyWitnessProgram(witSl)` returns a non-nil error exactly
when the rule's `verifyWitnessProgram` fails, and on nil leaves the engine
in a state of `WitnessOutcome`. -/
def WitnessProgramSpec (sc : SpendContext) : Prop :=
  ∀ (vm : Loc) (m : EngineMode) (ex : ExtrasState) (st : List (List UInt8))
    (cs : Option _root_.BtcVerified.Script.CodeSeparator) (wgt : Int)
    (BL : List (List UInt8)) (witSl : GoSlice) (w : _root_.BtcVerified.WitnessStack)
    (v : Nat) (p : List UInt8) (tbl : Loc),
    m.taprootCtx = null → Setup.WitnessModeRel (some (v, p)) m → m.version = W16 0 →
    m.dstackMinimal = false → m.astackMinimal = false →
    BL.length = (sint.Z m.scriptIdx).toNat → sc.tx.witnesses[sc.index]? = some w →
    st.length ≤ 1000 →
    {{ (ownEngineAt sc vm m (m.scriptIdx - 1) ex ⟨st, [], [], 0, 0, cs, wgt⟩ ∗
        ownSliceCap GoSlice ex.sig.scripts (DFrac.own 1) ∗ ownScripts ex.sig.scriptList BL ∗
        TxscriptSighash.ownWitness witSl w ∗ isOpcodeTable tbl : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
          go!"verifyWitnessProgram")) (Val #witSl))
    {{ (err : GoInterface), RET #err;
        (⌜err ≠ interface.nil ∧ witnessOk sc m v p = false⌝ ∗ ∃ m' j ex' s', ownEngineAt sc vm m' j ex' s') ∨
        (⌜err = interface.nil⌝ ∗ ∃ (m' : EngineMode) (j : w64) (ex' : ExtrasState)
          (s' : ExecState) (BL' : List (List UInt8)),
          ownEngineAt sc vm m' j ex' s' ∗ ownSliceCap GoSlice ex'.sig.scripts (DFrac.own 1) ∗
          ownScripts ex'.sig.scriptList BL' ∗
          ⌜m' = { m with taprootCtx := m'.taprootCtx } ∧
            WitnessOutcome sc m st BL (witnessOk sc m v p) m' j ex' s' BL'⌝) }}

end

end Exec
end TxscriptEngine
end Perennial
