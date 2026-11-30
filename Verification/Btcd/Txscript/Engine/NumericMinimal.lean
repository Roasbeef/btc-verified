import Txscript.Engine.Numeric
import Txscript.Engine.LiftMinimal

/-!
  # Numeric handlers with MINIMALDATA on: `OP_1ADD` and `OP_ADD`

  `Numeric.lean` proves `opcode1Add` and `opcodeAdd` against the rule with
  the data stack's minimal flag clear. With it set, `PopInt` decodes with
  `ScriptNum.read true 4` (`wpPopInt` holds for either flag), so the handler
  computes the stack function with each operand read minimally
  (`unaryStackMinimal`, `binaryStackMinimal`, `LiftMinimal.lean`). The proofs
  are those of `Numeric.lean` with that read; the bounds on operands hold
  for either read (`abs_lt_of_read_four`).

  The Lean rule reads operands without the minimal-encoding requirement
  (MINIMALDATA is policy), so with the flag set the handler is stated with
  the accept-only template `HandlerRefinesStrict`: a nil error comes with the
  rule's result, and a rule failure with a non-nil error. On minimally
  encoded operands the two stack functions are equal
  (`unaryStackMinimal_eq_of_isMinimal`, `binaryStackMinimal_eq_of_isMinimal`).

  Checked claims:
  * `stackHandler_opcode1Add_minimal`, `stackHandler_opcodeAdd_minimal`:
    with the flag set, the handler computes the stack function with the
    minimal read.
  * `refines_opcode1Add_minimal`, `refines_opcodeAdd_minimal`: accept-only
    under `dstackMinimal = true`.
  * `refines_opcode1Add_strict`, `refines_opcodeAdd_strict`: accept-only with
    no minimal-data cover.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute unary binary readNumber)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

/-- `opcode1Add` computes `OP_1ADD`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcode1Add_minimal [FuncUnfold txscript.v2.opcode1Add
    [] txscript.v2.opcode1Add.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcode1Add (unaryStackMinimal (· + 1)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) true (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStackMinimal StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    unfold readNumberMinimal
    cases hread : _root_.BtcVerified.Script.ScriptNum.read true 4 x with
    | none =>
      rw [hread] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_read_four hread
      have hsum : sint.Z (n + W64 1) = k + 1 := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (n + W64 1)
        (by rw [hsum]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hsum] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeAdd` computes `OP_ADD`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeAdd_minimal [FuncUnfold txscript.v2.opcodeAdd
    [] txscript.v2.opcodeAdd.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeAdd (binaryStackMinimal (· + ·)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) true (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStackMinimal StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x2 rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    have hsmall' : rest.length < 2 ^ 30 := by simp at hsmall; omega
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read true 4 x2 with
    | none =>
      rw [hread2] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      cases rest with
      | nil =>
        isplitr
        · ipureintro; exact Herr
        · iexists _; iexact Hd
      | cons x1 rest' =>
        have hr2 : readNumberMinimal x2 = .error .invalidNumber := by simp
            [readNumberMinimal, hread2]
        simp only [hr2]
        cases readNumberMinimal x1 with
        | ok a =>
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
        | error e =>
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
    | some b =>
      rw [hread2] at Hres
      obtain ⟨rfl, Hn0⟩ := Hres
      wp_auto
      wp_apply wpPopInt (dstackRef vm) true (rest.map ofU8)
        (by simp only [List.length_map]; omega) $$ [$Hd] as %n1 %err Hpost
      cases rest with
      | nil =>
        simp only [List.map_nil]
        icases Hpost with ⟨%Herr, Hd⟩
        obtain ⟨rfl, rfl⟩ := Herr
        simp only [stackError]
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; exact stackError_ne_nil _
        · iexists _; iexact Hd
      | cons x1 rest' =>
        simp only [List.map_cons]
        icases Hpost with ⟨%Hres, Hd⟩
        simp only [toU8_ofU8] at Hres
        have hr2 : readNumberMinimal x2 = .ok b := by simp [readNumberMinimal, hread2]
        simp only [hr2]
        unfold readNumberMinimal
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read true 4 x1 with
        | none =>
          rw [hread1] at Hres
          obtain ⟨rfl, Herr⟩ := Hres
          cases err
          all_goals first | exact absurd rfl Herr | skip
          wp_auto
          iapply HΦ
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
        | some a =>
          rw [hread1] at Hres
          obtain ⟨rfl, Hn1⟩ := Hres
          have ha := abs_lt_of_read_four hread1
          have hb := abs_lt_of_read_four hread2
          have hsum : sint.Z (n0 + n1) = a + b := by
            rw [abs_lt] at ha hb; rw [← Hn0, ← Hn1] at *; rw [add_comm (sint.Z n1)]; word
          wp_auto
          wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (n0 + n1)
            (by rw [hsum]; rw [abs_lt] at ha hb; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
          iapply HΦ
          isplitr
          · ipureintro; rfl
          · iExactEq Hd
            rw [hsum] at Hbs
            rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode1Add` is accept-only for `OP_1ADD` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcode1Add_minimal [FuncUnfold txscript.v2.opcode1Add
    [] txscript.v2.opcode1Add.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcode1Add (· = W8 0x8b) :=
  refines_of_stackHandler_minimal I X stackHandler_opcode1Add_minimal
    (unaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcode1Add` is accept-only for `OP_1ADD` whatever the MINIMALDATA flag. -/
theorem refines_opcode1Add_strict [FuncUnfold txscript.v2.opcode1Add [] txscript.v2.opcode1Add.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcode1Add (· = W8 0x8b) :=
  HandlerRefinesStrict.of_minimal (refines_opcode1Add I X) (refines_opcode1Add_minimal I X)

/-- `opcodeAdd` is accept-only for `OP_ADD` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeAdd_minimal [FuncUnfold txscript.v2.opcodeAdd [] txscript.v2.opcodeAdd.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeAdd (· = W8 0x93) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeAdd_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact binary_eq_liftStack _ s)

/-- `opcodeAdd` is accept-only for `OP_ADD` whatever the MINIMALDATA flag. -/
theorem refines_opcodeAdd_strict [FuncUnfold txscript.v2.opcodeAdd [] txscript.v2.opcodeAdd.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeAdd (· = W8 0x93) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeAdd I X) (refines_opcodeAdd_minimal I X)

end

end TxscriptEngine
end Perennial
