import Txscript.Engine.Compare
import Txscript.Engine.Arith.Binary

/-!
  # `OP_NUMEQUALVERIFY`

  `opcodeNumEqualVerify` is `opcodeNumEqual` followed, if that succeeded, by
  `abstractVerify(op, vm, ErrNumEqualVerify)`, which pops the pushed `0`/`1`
  and fails on `0`; the proof composes `stackHandler_opcodeNumEqual`
  (`Binary.lean`) with `wpAbstractVerify` (`Compare.lean`), as
  `OP_EQUALVERIFY` does. The Lean rule is `binary` of the equality test
  followed by `verifyTop`. The cover is `dstackMinimal = false`.

  Snapshot bodies unfolded: `opcodeNumEqualVerify`, `opcodeNumEqual`,
  `abstractVerify`; through the stack triples `stack.PopInt`,
  `stack.PushInt`, `stack.PopBool`, `asBool`, `scriptError`.

  Checked claims:
  * `stackHandler_opcodeNumEqualVerify`, `refines_opcodeNumEqualVerify`:
    `OP_NUMEQUALVERIFY` (`0x9d`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError castToBool)
open _root_.BtcVerified.Script.Interpreter (execute unary binary readNumber boolNumber verifyTop)

namespace TxscriptEngine

/-- The stack function of `OP_NUMEQUALVERIFY`: the equality test, then the
verification of its result. -/
def numEqualVerifyStack (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match binaryStack (fun a b => boolNumber (a = b)) st with
  | .ok st' => verifyStack .numEqualVerify st'
  | .error e => .error e

/-- A successful two-operand numeric step replaces two items by one. -/
theorem binaryStack_ok_cons (f : Int → Int → Int) {st st' : List (List UInt8)}
    (h : binaryStack f st = .ok st') :
    ∃ y rest, st' = y :: rest ∧ st.length = rest.length + 2 := by
  unfold binaryStack at h
  rcases st with _ | ⟨x2, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp only at h
    split at h
    · exact ⟨_, _, (Except.ok.inj h).symm, rfl⟩
    · cases h
    · cases h

/-- `OP_NUMEQUALVERIFY` is `liftStack` of its stack function. -/
theorem execute_numEqual_true (ctx : Context) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) :
    execute ctx data nextByte (.numEqual true) s = liftStack numEqualVerifyStack s := by
  simp only [execute, ite_true]
  rw [binary_eq_liftStack]
  unfold liftStack numEqualVerifyStack
  cases binaryStack (fun a b => boolNumber (a = b)) s.stack with
  | error e => rfl
  | ok st =>
    change verifyTop ScriptError.numEqualVerify _ = _
    rw [verifyTop_eq_liftStack]
    rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

/-- `opcodeNumEqualVerify` computes `OP_NUMEQUALVERIFY`'s stack function, with
MINIMALDATA off. -/
theorem stackHandler_opcodeNumEqualVerify
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeNumEqualVerify numEqualVerifyStack := by
  intro vm opp dataSl minimal st value name data hcov hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply (stackHandler_opcodeNumEqual vm opp dataSl minimal st value name data hcov hsmall)
    $$ [$Hd $Hop $Hdata] as %err Hpost
  unfold StackPost numEqualVerifyStack
  cases hb : binaryStack (fun a b => boolNumber (a = b)) st with
  | error e =>
    simp only [hb]
    icases Hpost with ⟨%Herr, %st', Hd⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact Herr
    · iexists _; iexact Hd
  | ok st1 =>
    simp only [hb]
    obtain ⟨y, rest, rfl, hlen⟩ := binaryStack_ok_cons _ hb
    icases Hpost with ⟨%Herr, Hd⟩
    subst Herr
    wp_auto
    wp_apply wpAbstractVerify vm opp value name minimal ((y :: rest).map ofU8) _
      (by simp only [List.length_map, List.length_cons]; omega) $$ [$Hd $Hop]
      as %err Hpost
    simp only [List.map_cons, toU8_ofU8]
    by_cases hy : castToBool y = true
    · simp only [verifyStack, hy, ite_true]
      icases Hpost with ⟨%Herr, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexact Hd
    · simp only [Bool.not_eq_true] at hy
      simp only [verifyStack, hy, Bool.false_eq_true, ite_false]
      icases Hpost with ⟨%Herr, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd

/-- `opcodeNumEqualVerify` refines `OP_NUMEQUALVERIFY` with MINIMALDATA off. -/
theorem refines_opcodeNumEqualVerify
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
      txscript.v2.opcodeNumEqualVerify (· = W8 0x9d) :=
  refines_of_stackHandler I X stackHandler_opcodeNumEqualVerify
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      change execute ctx data nextByte (Opcode.numEqual true) s = _
      exact execute_numEqual_true ctx data nextByte s)

end

end TxscriptEngine
end Perennial
