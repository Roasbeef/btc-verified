import Txscript.Engine.Loop.Step
import Txscript.Engine.Loop.Table
import Txscript.Engine.Loop.StepInv
import Txscript.Engine.Loop.StepRepProved

/-!
  # `Step` under the rule-state invariant

  `refines_step` (`Step.lean`) assumes, among others, three numeric facts
  about the Lean state: both stacks together hold fewer than `2 ^ 30`
  elements before the opcode (`ExecPre.small`) and after `dispatch`
  (`hsize`), and the operation count is below `2 ^ 62`
  (`ExecPre.opCountSmall`). `refines_step_inv` restates it with these
  replaced by `StepInv ctx s` (`StepInv.lean`), which holds initially and is
  preserved by every rule step. `refines_step_concrete` specialises it to
  the concrete `stepRep` (`StepRepProved.lean`), where `checkValidPC`'s
  invariant is `True` and `CountedNoData` follows from `Token.read`
  (`countedNoData_next`); the byte-offset bound follows from a script
  shorter than `2 ^ 31` bytes.

  The signature handlers' covers in `DispatchCover` ask, of the state after
  counting the opcode, for the code separator to lie within the running
  script (`CodeSepInScript`), the operation count to be below `2 ^ 62`
  (`MultiSigPre`, `MultiSigWitnessV0Pre`) and the tapscript budget to be at
  least `-2 ^ 31 + 50` (`TapBudgetFits`). `StepInv` gives all three once the
  signature view's running script is the context's (a field of each
  signature cover): `codeSepInScript_of_count`, `multiSigPre_of_count`,
  `tapBudgetFits_of_count`.

  Checked claims:
  * `codeSepInScript_of_count`, `multiSigPre_of_count`,
    `tapBudgetFits_of_count`: the statements above.
  * `countedNoData_next`: the token a successful `next` records has no data
    when its opcode is above `OP_16`.
  * `offset_next_le`: a successful `next` leaves the offset within the
    script.
  * `refines_step_inv`: `refines_step` with the stack-size and
    operation-count hypotheses replaced by `StepInv`.
  * `refines_step_concrete`: `refines_step_inv` for the concrete tokenizer
    and extras, without the `checkValidPC` and `CountedNoData` hypotheses.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState LittleEndianUint16Spec LittleEndianUint32Spec)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcVerified.Script.Interpreter (countOpcode dispatch step)

namespace TxscriptEngine

/-- The token a successful `next` records has no data when its opcode is
above `OP_16`. -/
theorem countedNoData_next (st : TokenizerState) (h : st.next.1 = true) :
    CountedNoData (Setup.lastByteOf st.next.2) (toU8 st.next.2.lastData) := by
  unfold TokenizerState.next at h ⊢
  cases hf : st.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at h
  | cons op rest =>
    simp only [hr] at h ⊢
    split at h
    · rename_i tok rest' heq
      intro hop
      simp only [Setup.lastByteOf, Option.map_some, Option.getD_some] at hop
      have hd := read_countedNoData heq (by simpa using hop)
      simp [TokenizerState.lastData, hd]
    · cases h

/-- A successful `next` leaves the offset within the script. -/
theorem offset_next_le (st : TokenizerState) (h : st.next.1 = true) :
    st.next.2.offset ≤ st.script.length := by
  unfold TokenizerState.next at h ⊢
  cases hf : st.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at h
  | cons op rest =>
    simp only [hr] at h ⊢
    split at h
    · exact Nat.sub_le _ _
    · cases h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

variable {I : TokenizerRep GF} {X : ExtrasRep GF}

/-- Under `StepInv`, after counting the opcode the last code separator lies
within the running script, when the signature view's script is the
context's. -/
theorem codeSepInScript_of_count {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} {s s1 : ExecState} {b : UInt8} (hinv : StepInv ctx s)
    (hc : countOpcode ctx b s = .ok s1) (hs : toU8 (S.view F.extra).scriptBytes = ctx.script) :
    Sig.CodeSepInScript I S F ctx s1 := by
  have h := (hinv.countOpcode hc).2.1
  unfold Sig.CodeSepInScript
  rw [← hs, TxscriptCrypto.length_toU8] at h
  exact h

/-- Under `StepInv`, after counting the opcode `MultiSigPre` holds, when the
signature view's script is the context's. -/
theorem multiSigPre_of_count {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} {s s1 : ExecState} {b : UInt8} (hinv : StepInv ctx s)
    (hc : countOpcode ctx b s = .ok s1) (hs : toU8 (S.view F.extra).scriptBytes = ctx.script) :
    Sig.MultiSigPre I S F ctx s1 :=
  ⟨codeSepInScript_of_count hinv hc hs, (hinv.countOpcode hc).1⟩

/-- Under `StepInv`, after counting the opcode the tapscript budget is at
least `-2 ^ 31 + 50`. -/
theorem tapBudgetFits_of_count {F : EngineFrame I.State X.State} {ctx : Context}
    {s s1 : ExecState} {b : UInt8} (hinv : StepInv ctx s) (hc : countOpcode ctx b s = .ok s1) :
    Sig.TapBudgetFits I F ctx s1 :=
  (hinv.countOpcode hc).2.2

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]

/-- **`Step` on a non-final token, under `StepInv`.** As `refines_step`,
with the stack-size and operation-count hypotheses replaced by the rule-state
invariant: with `StepRep`, the program counter valid, `Next()` reading a
token after which `Done()` is false, the tokenizer's position, offset and
`CountedNoData` facts, the dispatch refinement and its precondition after
counting: `vm.Step()` returns `(false, nil)` exactly when the Lean `step` on
the token succeeds, the engine then representing the new state; otherwise a
non-nil error. -/
theorem refines_step_inv (R : StepRep I X) {pre : StepPre I X}
    (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context) (s : ExecState)
    (hvalid : R.ValidPC F.mode F.extra) (hnext : (R.next F.tok).1 = true)
    (D : DispatchRefines I X pre (R.lastByte (R.next F.tok).2))
    (hcov : ExecCover I X F) (hinv : StepInv ctx s)
    (hpos : I.opcodePos (R.next F.tok).2 = (s.opcodePosition : Int))
    (hoff : I.offset (R.next F.tok).2 < 2 ^ 31) (hposSmall : s.opcodePosition < 2 ^ 31)
    (hnd : CountedNoData (R.lastByte (R.next F.tok).2) (toU8 (R.lastData (R.next F.tok).2)))
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec (R.lastByte (R.next F.tok).2)) s = .ok s1 →
      pre { F with tok := (R.next F.tok).2 } ctx s1 (R.lastData (R.next F.tok).2))
    (hdone : R.done (R.next F.tok).2 = false) :
    {{ (ownEngine I X vm F ctx s : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        StepPost I X vm { F with tok := (R.next F.tok).2 } ctx
          (step ctx ⟨UInt8.ofBitVec (R.lastByte (R.next F.tok).2),
            toU8 (R.lastData (R.next F.tok).2)⟩ (I.offset (R.next F.tok).2) s) done err }} :=
  refines_step R vm F ctx s hvalid hnext D hcov
    ⟨hpos, hinv.small, hoff, hposSmall, hinv.opCount_lt, hnd⟩ hpre
    (fun _ hd => hinv.dispatch_small hd) hdone

variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- **`Step` on a non-final token, concrete tokenizer and extras.** For the
`StepRep` of the tokenizer worker's `ownTokenizer` and the extras of the
spend `sc`, a tokenizer state whose script is shorter than `2 ^ 31` bytes
and on which `next` reads a token after which `Done()` is false, `StepInv`,
the opcode positions agreeing, the dispatch refinement and its
precondition after counting: `vm.Step()` returns `(false, nil)` exactly when
the Lean `step` on the token succeeds, the engine then representing the new
state; otherwise a non-nil error. -/
theorem refines_step_concrete (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (sc : SpendContext)
    {pre : StepPre (Setup.tokenizerRep GF) (Setup.extrasRep GF sc)} (vm : Loc)
    (F : EngineFrame TokenizerState Setup.ExtrasState) (ctx : Context) (s : ExecState)
    (hnext : F.tok.next.1 = true) (hscript : F.tok.script.length < 2 ^ 31)
    (D : DispatchRefines (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) pre
      (Setup.lastByteOf F.tok.next.2))
    (hcov : ExecCover (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) F) (hinv : StepInv ctx s)
    (hpos : F.tok.next.2.position = (s.opcodePosition : Int))
    (hposSmall : s.opcodePosition < 2 ^ 31)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2)) s = .ok s1 →
      pre { F with tok := F.tok.next.2 } ctx s1 F.tok.next.2.lastData)
    (hdone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = false) :
    {{ (ownEngine (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) vm F ctx s : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        StepPost (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) vm { F with tok := F.tok.next.2 }
          ctx (step ctx ⟨UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2),
            toU8 F.tok.next.2.lastData⟩ F.tok.next.2.offset s) done err }} :=
  refines_step_inv (Setup.stepRep le16 le32 sc) vm F ctx s trivial hnext D hcov hinv hpos
    (lt_of_le_of_lt (offset_next_le F.tok hnext) hscript) hposSmall
    (countedNoData_next F.tok hnext) hpre hdone

end

end TxscriptEngine
end Perennial
