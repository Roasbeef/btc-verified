import Txscript.Engine.Arith.NumEqualVerify
import Txscript.Engine.Arith.BinaryMinimal

/-!
  # `OP_NUMEQUALVERIFY` with MINIMALDATA on

  `NumEqualVerify.lean` composes `stackHandler_opcodeNumEqual` with
  `wpAbstractVerify` under the data stack's minimal flag clear. With it set,
  the same composition over `stackHandler_opcodeNumEqual_minimal`
  (`BinaryMinimal.lean`) computes `numEqualVerifyStackMinimal`: the equality
  test with the operands read minimally, then the verification of its
  result. That function is stricter than the rule's `numEqualVerifyStack`,
  and the handler theorems with the flag set use the accept-only template
  `HandlerRefinesStrict` (`HandlerMinimal.lean`).

  Checked claims:
  * `binaryStackMinimal_ok_cons`: a successful two-operand step with the
    minimal read replaces two items by one.
  * `numEqualVerifyStackMinimal_stricter`: the stack function with the
    minimal read is stricter than the rule's.
  * `stackHandler_opcodeNumEqualVerify_minimal`: with the flag set, the
    handler computes `numEqualVerifyStackMinimal`.
  * `refines_opcodeNumEqualVerify_minimal`,
    `refines_opcodeNumEqualVerify_strict`: accept-only for `0x9d` under
    `dstackMinimal = true`, and with no minimal-data cover.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError castToBool)
open _root_.BtcVerified.Script.Interpreter (execute unary binary readNumber boolNumber verifyTop)

namespace TxscriptEngine

/-- The stack function of `OP_NUMEQUALVERIFY` with the operands read
minimally: the equality test, then the verification of its result. -/
def numEqualVerifyStackMinimal (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match binaryStackMinimal (fun a b => boolNumber (a = b)) st with
  | .ok st' => verifyStack .numEqualVerify st'
  | .error e => .error e

/-- A successful two-operand numeric step with the minimal read replaces two
items by one. -/
theorem binaryStackMinimal_ok_cons (f : Int → Int → Int) {st st' : List (List UInt8)}
    (h : binaryStackMinimal f st = .ok st') :
    ∃ y rest, st' = y :: rest ∧ st.length = rest.length + 2 :=
  binaryStack_ok_cons f (binaryStackMinimal_stricter f st st' h)

/-- `OP_NUMEQUALVERIFY`'s stack function with the minimal read is stricter
than the rule's. -/
theorem numEqualVerifyStackMinimal_stricter :
    StackStricter numEqualVerifyStackMinimal numEqualVerifyStack := by
  intro st st' h
  unfold numEqualVerifyStackMinimal at h
  unfold numEqualVerifyStack
  cases hb : binaryStackMinimal (fun a b => boolNumber (a = b)) st with
  | error e => rw [hb] at h; cases h
  | ok st1 =>
    rw [hb] at h
    rw [binaryStackMinimal_stricter _ st st1 hb]
    exact h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

/-- With MINIMALDATA on, `opcodeNumEqualVerify` computes
`numEqualVerifyStackMinimal`. -/
theorem stackHandler_opcodeNumEqualVerify_minimal
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeNumEqualVerify
      numEqualVerifyStackMinimal := by
  intro vm opp dataSl minimal st value name data hcov hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply (stackHandler_opcodeNumEqual_minimal vm opp dataSl minimal st value name data hcov
    hsmall) $$ [$Hd $Hop $Hdata] as %err Hpost
  unfold StackPost numEqualVerifyStackMinimal
  cases hb : binaryStackMinimal (fun a b => boolNumber (a = b)) st with
  | error e =>
    simp only
    icases Hpost with ⟨%Herr, %st', Hd⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact Herr
    · iexists _; iexact Hd
  | ok st1 =>
    simp only
    obtain ⟨y, rest, rfl, hlen⟩ := binaryStackMinimal_ok_cons _ hb
    icases Hpost with ⟨%Herr, Hd⟩
    subst Herr
    wp_auto
    wp_apply wpAbstractVerify vm opp value name minimal ((y :: rest).map ofU8) _
      (by simp only [List.length_map, List.length_cons]; omega) $$ [$Hd $Hop]
      as %err Hpost
    simp only [toU8_ofU8]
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

/-- `opcodeNumEqualVerify` is accept-only for `OP_NUMEQUALVERIFY` with
MINIMALDATA on: it returns nil only with the rule's result, and an error
whenever the rule fails. -/
theorem refines_opcodeNumEqualVerify_minimal
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeNumEqualVerify (· = W8 0x9d) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeNumEqualVerify_minimal
    numEqualVerifyStackMinimal_stricter
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      change execute ctx data nextByte (Opcode.numEqual true) s = _
      exact execute_numEqual_true ctx data nextByte s)

/-- `opcodeNumEqualVerify` is accept-only for `OP_NUMEQUALVERIFY` whatever
the MINIMALDATA flag. -/
theorem refines_opcodeNumEqualVerify_strict
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeNumEqualVerify (· = W8 0x9d) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeNumEqualVerify I X)
    (refines_opcodeNumEqualVerify_minimal I X)

end

end TxscriptEngine
end Perennial
