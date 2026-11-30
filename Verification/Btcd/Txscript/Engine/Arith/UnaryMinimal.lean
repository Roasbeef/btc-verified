import Txscript.Engine.Arith.Unary
import Txscript.Engine.LiftMinimal

/-!
  # Unary numeric handlers with MINIMALDATA on

  `Unary.lean` proves `OP_1SUB`, `OP_NEGATE`, `OP_ABS`, `OP_NOT` and
  `OP_0NOTEQUAL` with the data stack's minimal flag clear. With it set,
  `PopInt` reads the operand with `ScriptNum.read true 4`, and each handler
  computes `unaryStackMinimal` of its function (`LiftMinimal.lean`). The
  proofs are those of `Unary.lean` with that read. The rule reads without the
  minimal-encoding requirement, so the handler theorems with the flag set
  use the accept-only template `HandlerRefinesStrict` (`HandlerMinimal.lean`).

  Checked claims:
  * `stackHandler_opcode1Sub_minimal`, `stackHandler_opcodeNegate_minimal`,
    `stackHandler_opcodeAbs_minimal`, `stackHandler_opcodeNot_minimal`,
    `stackHandler_opcode0NotEqual_minimal`: with the flag set, the handler
    computes the unary stack function with the minimal read.
  * `refines_opcode1Sub_minimal` (`0x8c`), `refines_opcodeNegate_minimal`
    (`0x8f`), `refines_opcodeAbs_minimal` (`0x90`), `refines_opcodeNot_minimal`
    (`0x91`), `refines_opcode0NotEqual_minimal` (`0x92`): accept-only under
    `dstackMinimal = true`.
  * `refines_opcode1Sub_strict`, `refines_opcodeNegate_strict`,
    `refines_opcodeAbs_strict`, `refines_opcodeNot_strict`,
    `refines_opcode0NotEqual_strict`: accept-only with no minimal-data cover.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute unary binary readNumber boolNumber)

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

/-- `opcode1Sub` computes `OP_1SUB`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcode1Sub_minimal [FuncUnfold txscript.v2.opcode1Sub
    [] txscript.v2.opcode1Sub.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcode1Sub (unaryStackMinimal (· - 1)) := by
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
      have hsum : sint.Z (n - W64 1) = k - 1 := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (n - W64 1)
        (by rw [hsum]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hsum] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeAbs` computes `OP_ABS`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeAbs_minimal [FuncUnfold txscript.v2.opcodeAbs
    [] txscript.v2.opcodeAbs.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeAbs (unaryStackMinimal
        (fun n => |n|)) := by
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
      have hk' := hk
      rw [abs_lt] at hk'
      wp_auto
      wp_if_destruct
      · have hneg : sint.Z (-n) = -k := by rw [← Hn] at hk' ⊢; word
        have hlt : k < 0 := by
          rw [← Hn]; simpa using ‹sint.Z n < sint.Z (W64 0)›
        wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (-n)
          (by rw [hneg]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          rw [hneg] at Hbs
          rw [abs_of_neg hlt, List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
      · have hge : 0 ≤ k := by
          rw [← Hn]; simpa using ‹¬ sint.Z n < sint.Z (W64 0)›
        wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) n
          (by rw [Hn]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          rw [Hn] at Hbs
          rw [abs_of_nonneg hge, List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeNegate` computes `OP_NEGATE`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeNegate_minimal
    [FuncUnfold txscript.v2.opcodeNegate [] txscript.v2.opcodeNegate.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeNegate (unaryStackMinimal (- ·)) := by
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
      have hneg : sint.Z (-n) = -k := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (-n)
        (by rw [hneg]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hneg] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeNot` computes `OP_NOT`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeNot_minimal [FuncUnfold txscript.v2.opcodeNot
    [] txscript.v2.opcodeNot.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeNot (unaryStackMinimal
        (fun n => boolNumber (n = 0))) := by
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
      wp_auto
      wp_if_destruct
      · have hc : k = 0 := by
          rw [← Hn]; word
        wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (W64 1)
          (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          have h1 : sint.Z (W64 1) = 1 := by word
          rw [h1] at Hbs
          simp only [boolNumber, hc, ite_true]
          rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
      · have hc : k ≠ 0 := by
          rw [← Hn]; intro h; apply Hif; word
        wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (W64 0)
          (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          have h1 : sint.Z (W64 0) = 0 := by word
          rw [h1] at Hbs
          simp only [boolNumber, hc, ite_false]
          rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode0NotEqual` computes `OP_0NOTEQUAL`'s stack function with the operands read minimally,
with MINIMALDATA on. -/
theorem stackHandler_opcode0NotEqual_minimal
    [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcode0NotEqual (unaryStackMinimal
        (fun n => boolNumber (n ≠ 0))) := by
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
      wp_auto
      wp_if_destruct
      · have hc : k = 0 := by
          rw [← Hn]; word
        wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (W64 0)
          (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          have h1 : sint.Z (W64 0) = 0 := by word
          rw [h1] at Hbs
          simp only [boolNumber, hc, ne_eq, not_true_eq_false, ite_false]
          rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
      · have hc : k ≠ 0 := by
          rw [← Hn]; intro h; apply Hif; word
        wp_apply wpPushInt (dstackRef vm) true (rest.map ofU8) (W64 1)
          (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          have h1 : sint.Z (W64 1) = 1 := by word
          rw [h1] at Hbs
          simp only [boolNumber, ne_eq, hc, not_false_eq_true, ite_true]
          rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode1Sub` is accept-only for `OP_1SUB` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcode1Sub_minimal [FuncUnfold txscript.v2.opcode1Sub
    [] txscript.v2.opcode1Sub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcode1Sub (· = W8 0x8c) :=
  refines_of_stackHandler_minimal I X stackHandler_opcode1Sub_minimal
    (unaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcode1Sub` is accept-only for `OP_1SUB` whatever the MINIMALDATA flag. -/
theorem refines_opcode1Sub_strict [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcode1Sub (· = W8 0x8c) :=
  HandlerRefinesStrict.of_minimal (refines_opcode1Sub I X) (refines_opcode1Sub_minimal I X)

/-- `opcodeNegate` is accept-only for `OP_NEGATE` with MINIMALDATA on: it returns nil only with
the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeNegate_minimal [FuncUnfold txscript.v2.opcodeNegate
    [] txscript.v2.opcodeNegate.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeNegate (· = W8 0x8f) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeNegate_minimal
    (unaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcodeNegate` is accept-only for `OP_NEGATE` whatever the MINIMALDATA flag. -/
theorem refines_opcodeNegate_strict [FuncUnfold txscript.v2.opcodeNegate
    [] txscript.v2.opcodeNegate.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeNegate (· = W8 0x8f) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeNegate I X) (refines_opcodeNegate_minimal I X)

/-- `opcodeAbs` is accept-only for `OP_ABS` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeAbs_minimal [FuncUnfold txscript.v2.opcodeAbs [] txscript.v2.opcodeAbs.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeAbs (· = W8 0x90) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeAbs_minimal
    (unaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcodeAbs` is accept-only for `OP_ABS` whatever the MINIMALDATA flag. -/
theorem refines_opcodeAbs_strict [FuncUnfold txscript.v2.opcodeAbs [] txscript.v2.opcodeAbs.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeAbs (· = W8 0x90) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeAbs I X) (refines_opcodeAbs_minimal I X)

/-- `opcodeNot` is accept-only for `OP_NOT` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeNot_minimal [FuncUnfold txscript.v2.opcodeNot [] txscript.v2.opcodeNot.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeNot (· = W8 0x91) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeNot_minimal
    (unaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcodeNot` is accept-only for `OP_NOT` whatever the MINIMALDATA flag. -/
theorem refines_opcodeNot_strict [FuncUnfold txscript.v2.opcodeNot [] txscript.v2.opcodeNot.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeNot (· = W8 0x91) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeNot I X) (refines_opcodeNot_minimal I X)

/-- `opcode0NotEqual` is accept-only for `OP_0NOTEQUAL` with MINIMALDATA on: it returns nil only
with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcode0NotEqual_minimal
    [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcode0NotEqual (· = W8 0x92) :=
  refines_of_stackHandler_minimal I X stackHandler_opcode0NotEqual_minimal
    (unaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcode0NotEqual` is accept-only for `OP_0NOTEQUAL` whatever the MINIMALDATA flag. -/
theorem refines_opcode0NotEqual_strict
    [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcode0NotEqual (· = W8 0x92) :=
  HandlerRefinesStrict.of_minimal (refines_opcode0NotEqual I X)
      (refines_opcode0NotEqual_minimal I X)

end

end TxscriptEngine
end Perennial
