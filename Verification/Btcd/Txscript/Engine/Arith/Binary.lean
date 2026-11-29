import Txscript.Engine.Numeric

/-!
  # Binary numeric handlers: `OP_SUB`, `OP_BOOLAND`, `OP_BOOLOR`, `OP_NUMEQUAL`,
  `OP_NUMNOTEQUAL`, `OP_LESSTHAN`, `OP_GREATERTHAN`, `OP_LESSTHANOREQUAL`,
  `OP_GREATERTHANOREQUAL`, `OP_MIN`, `OP_MAX`

  Each handler pops `v0` (the top) and then `v1` with `PopInt` and pushes a
  number with `PushInt`, as `opcodeAdd` (`Numeric.lean`, whose proof these
  follow). The Lean rule's operands are `a = v1` (the lower item) and
  `b = v0` (the top), so `OP_SUB` pushes `v1 - v0` and the comparisons test
  `v1 < v0` and so on; `Min` and `Max` push `v1` when `v1 < v0` (respectively
  `v1 > v0`) and `v0` otherwise. Operands are below `2 ^ 31` in magnitude, so
  the difference is exact in `int64` and never reaches `-2 ^ 63`. The
  Boolean-valued handlers push `0` or `1` (each branch of the Go `if` pushes
  a constant). The cover is `dstackMinimal = false`, as in `Numeric.lean`.

  Snapshot bodies unfolded: `opcodeSub`, `opcodeBoolAnd`, `opcodeBoolOr`,
  `opcodeNumEqual`, `opcodeNumNotEqual`, `opcodeLessThan`,
  `opcodeGreaterThan`, `opcodeLessThanOrEqual`, `opcodeGreaterThanOrEqual`,
  `opcodeMin`, `opcodeMax`; through the stack triples `stack.PopInt` and
  `stack.PushInt`.

  Checked claims:
  * `refines_opcodeSub` (`0x94`), `refines_opcodeBoolAnd` (`0x9a`),
    `refines_opcodeBoolOr` (`0x9b`), `refines_opcodeNumEqual` (`0x9c`),
    `refines_opcodeNumNotEqual` (`0x9e`), `refines_opcodeLessThan` (`0x9f`),
    `refines_opcodeGreaterThan` (`0xa0`),
    `refines_opcodeLessThanOrEqual` (`0xa1`),
    `refines_opcodeGreaterThanOrEqual` (`0xa2`), `refines_opcodeMin` (`0xa3`),
    `refines_opcodeMax` (`0xa4`): the Go handler agrees with the Lean
    `binary` rule, including the error cases.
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
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

theorem stackHandler_opcodeSub
    [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeSub
      (binaryStack (· - ·)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          have hsum : sint.Z (n1 - n0) = a - b := by
            rw [← Hn0, ← Hn1]; word
          wp_auto
          wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (n1 - n0)
            (by rw [hsum]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
          iapply HΦ
          isplitr
          · ipureintro; rfl
          · iExactEq Hd
            rw [hsum] at Hbs
            rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeSub` refines `OP_SUB` with MINIMALDATA off. -/
theorem refines_opcodeSub
    [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeSub
      (· = W8 0x94) :=
  refines_of_stackHandler I X stackHandler_opcodeSub
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeLessThan
    [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeLessThan
      (binaryStack (fun a b => boolNumber (a < b))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeLessThan` refines `OP_LESSTHAN` with MINIMALDATA off. -/
theorem refines_opcodeLessThan
    [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeLessThan
      (· = W8 0x9f) :=
  refines_of_stackHandler I X stackHandler_opcodeLessThan
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeGreaterThan
    [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeGreaterThan
      (binaryStack (fun a b => boolNumber (a > b))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeGreaterThan` refines `OP_GREATERTHAN` with MINIMALDATA off. -/
theorem refines_opcodeGreaterThan
    [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeGreaterThan
      (· = W8 0xa0) :=
  refines_of_stackHandler I X stackHandler_opcodeGreaterThan
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeLessThanOrEqual
    [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeLessThanOrEqual
      (binaryStack (fun a b => boolNumber (a ≤ b))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a ≤ b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a ≤ b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeLessThanOrEqual` refines `OP_LESSTHANOREQUAL` with MINIMALDATA off. -/
theorem refines_opcodeLessThanOrEqual
    [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeLessThanOrEqual
      (· = W8 0xa1) :=
  refines_of_stackHandler I X stackHandler_opcodeLessThanOrEqual
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeGreaterThanOrEqual
    [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual [] txscript.v2.opcodeGreaterThanOrEqual.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeGreaterThanOrEqual
      (binaryStack (fun a b => boolNumber (a ≥ b))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a ≥ b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a ≥ b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeGreaterThanOrEqual` refines `OP_GREATERTHANOREQUAL` with MINIMALDATA off. -/
theorem refines_opcodeGreaterThanOrEqual
    [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual [] txscript.v2.opcodeGreaterThanOrEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeGreaterThanOrEqual
      (· = W8 0xa2) :=
  refines_of_stackHandler I X stackHandler_opcodeGreaterThanOrEqual
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- `OP_NUMEQUAL` is `binary` of the equality test. -/
theorem execute_numEqual_false (ctx : Context) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) :
    execute ctx data nextByte (.numEqual false) s =
      binary (fun a b => boolNumber (a = b)) s := by
  simp only [execute]
  cases binary (fun a b => boolNumber (a = b)) s <;> rfl

theorem stackHandler_opcodeNumEqual
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeNumEqual
      (binaryStack (fun a b => boolNumber (a = b))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a = b := by
              rw [← Hn1, ← Hn0, Hif]
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a = b := by
              rw [← Hn1, ← Hn0]; intro h; apply Hif; word
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeNumEqual` refines `OP_NUMEQUAL` with MINIMALDATA off. -/
theorem refines_opcodeNumEqual
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeNumEqual
      (· = W8 0x9c) :=
  refines_of_stackHandler I X stackHandler_opcodeNumEqual
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      change execute ctx data nextByte (Opcode.numEqual false) s = _
      rw [execute_numEqual_false]; exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeNumNotEqual
    [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeNumNotEqual
      (binaryStack (fun a b => boolNumber (a ≠ b))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : ¬ a ≠ b := by
              rw [← Hn1, ← Hn0, Hif]; simp
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : a ≠ b := by
              rw [← Hn1, ← Hn0]; intro h; apply Hif; word
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeNumNotEqual` refines `OP_NUMNOTEQUAL` with MINIMALDATA off. -/
theorem refines_opcodeNumNotEqual
    [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeNumNotEqual
      (· = W8 0x9e) :=
  refines_of_stackHandler I X stackHandler_opcodeNumNotEqual
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeBoolAnd
    [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeBoolAnd
      (binaryStack (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : ¬ (a ≠ 0 ∧ b ≠ 0) := by
              intro h; apply h.2; rw [← Hn0]; word
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · wp_if_destruct
            · have hc : ¬ (a ≠ 0 ∧ b ≠ 0) := by
                intro h; apply h.1; rw [← Hn1]; word
              wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 0) = 0 := by word
                rw [h1] at Hbs
                simp only [boolNumber, hc, ↓reduceIte]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
            · have hc : a ≠ 0 ∧ b ≠ 0 := by
                refine ⟨?_, ?_⟩
                · rw [← Hn1]; intro h; apply Hif; word
                · rw [← Hn0]; intro h; apply ‹¬ n0 = W64 0›; word
              wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 1) = 1 := by word
                rw [h1] at Hbs
                simp only [boolNumber, if_pos hc]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeBoolAnd` refines `OP_BOOLAND` with MINIMALDATA off. -/
theorem refines_opcodeBoolAnd
    [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeBoolAnd
      (· = W8 0x9a) :=
  refines_of_stackHandler I X stackHandler_opcodeBoolAnd
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeBoolOr
    [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeBoolOr
      (binaryStack (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · wp_if_destruct
            · have hc : ¬ (a ≠ 0 ∨ b ≠ 0) := by
                rintro (h | h)
                · apply h; rw [← Hn1]; word
                · apply h; rw [← Hn0]; word
              wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 0)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 0) = 0 := by word
                rw [h1] at Hbs
                simp only [boolNumber, if_neg hc]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
            · have hc : a ≠ 0 ∨ b ≠ 0 := by
                exact Or.inl (by rw [← Hn1]; intro h; apply Hif; word)
              wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 1) = 1 := by word
                rw [h1] at Hbs
                simp only [boolNumber, if_pos hc]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : a ≠ 0 ∨ b ≠ 0 := by
              exact Or.inr (by rw [← Hn0]; intro h; apply Hif; word)
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, if_pos hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeBoolOr` refines `OP_BOOLOR` with MINIMALDATA off. -/
theorem refines_opcodeBoolOr
    [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeBoolOr
      (· = W8 0x9b) :=
  refines_of_stackHandler I X stackHandler_opcodeBoolOr
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeMin
    [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeMin
      (binaryStack (fun a b => if a < b then a else b)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) n1
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn1] at Hbs
              simp only [if_pos hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) n0
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn0] at Hbs
              simp only [if_neg hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeMin` refines `OP_MIN` with MINIMALDATA off. -/
theorem refines_opcodeMin
    [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeMin
      (· = W8 0xa3) :=
  refines_of_stackHandler I X stackHandler_opcodeMin
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

theorem stackHandler_opcodeMax
    [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeMax
      (binaryStack (fun a b => if a > b then a else b)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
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
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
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
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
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
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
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
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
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
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) n1
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn1] at Hbs
              simp only [if_pos hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) n0
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn0] at Hbs
              simp only [if_neg hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeMax` refines `OP_MAX` with MINIMALDATA off. -/
theorem refines_opcodeMax
    [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeMax
      (· = W8 0xa4) :=
  refines_of_stackHandler I X stackHandler_opcodeMax
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

end
end TxscriptEngine
end Perennial
