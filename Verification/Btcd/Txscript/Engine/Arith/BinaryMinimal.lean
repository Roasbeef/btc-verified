import Txscript.Engine.Arith.Binary
import Txscript.Engine.LiftMinimal

/-!
  # Binary numeric handlers with MINIMALDATA on

  `Binary.lean` proves the eleven two-operand handlers (`OP_SUB` to
  `OP_MAX`) with the data stack's minimal flag clear. With it set, `PopInt`
  reads each operand with `ScriptNum.read true 4`, and each handler computes
  `binaryStackMinimal` of its function (`LiftMinimal.lean`). The proofs are
  those of `Binary.lean` with that read. The rule reads without the
  minimal-encoding requirement, so the handler theorems with the flag set
  use the accept-only template `HandlerRefinesStrict` (`HandlerMinimal.lean`).

  Checked claims:
  * `stackHandler_opcodeX_minimal` for `X` in `Sub`, `LessThan`,
    `GreaterThan`, `LessThanOrEqual`, `GreaterThanOrEqual`, `NumEqual`,
    `NumNotEqual`, `BoolAnd`, `BoolOr`, `Min`, `Max`: with the flag set, the
    handler computes the binary stack function with the minimal read.
  * `refines_opcodeX_minimal` for the same eleven handlers: accept-only under
    `dstackMinimal = true`.
  * `refines_opcodeX_strict` for the same eleven handlers: accept-only with
    no minimal-data cover.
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

/-- `opcodeSub` computes its stack function with the operands read minimally, with MINIMALDATA
on. -/
theorem stackHandler_opcodeSub_minimal
    [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeSub
      (binaryStackMinimal (· - ·)) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          have hsum : sint.Z (n1 - n0) = a - b := by
            rw [← Hn0, ← Hn1]; word
          wp_auto
          wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (n1 - n0)
            (by rw [hsum]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
          iapply HΦ
          isplitr
          · ipureintro; rfl
          · iExactEq Hd
            rw [hsum] at Hbs
            rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeLessThan` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeLessThan_minimal
    [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeLessThan
      (binaryStackMinimal (fun a b => boolNumber (a < b))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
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
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeGreaterThan` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeGreaterThan_minimal
    [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeGreaterThan
      (binaryStackMinimal (fun a b => boolNumber (a > b))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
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
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeLessThanOrEqual` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeLessThanOrEqual_minimal
    [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeLessThanOrEqual
      (binaryStackMinimal (fun a b => boolNumber (a ≤ b))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a ≤ b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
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
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeGreaterThanOrEqual` computes its stack function with the operands read minimally,
with MINIMALDATA on. -/
theorem stackHandler_opcodeGreaterThanOrEqual_minimal
    [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual [] txscript.v2.opcodeGreaterThanOrEqual.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeGreaterThanOrEqual
      (binaryStackMinimal (fun a b => boolNumber (a ≥ b))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a ≥ b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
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
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeNumEqual` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeNumEqual_minimal
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeNumEqual
      (binaryStackMinimal (fun a b => boolNumber (a = b))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a = b := by
              rw [← Hn1, ← Hn0, Hif]
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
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
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeNumNotEqual` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeNumNotEqual_minimal
    [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeNumNotEqual
      (binaryStackMinimal (fun a b => boolNumber (a ≠ b))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : ¬ a ≠ b := by
              rw [← Hn1, ← Hn0, Hif]; simp
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 0) = 0 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : a ≠ b := by
              rw [← Hn1, ← Hn0]; intro h; apply Hif; word
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, hc, ↓reduceIte, ne_eq, not_false_eq_true]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeBoolAnd` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeBoolAnd_minimal
    [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeBoolAnd
      (binaryStackMinimal (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0))) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : ¬ (a ≠ 0 ∧ b ≠ 0) := by
              intro h; apply h.2; rw [← Hn0]; word
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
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
              wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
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
              wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 1) = 1 := by word
                rw [h1] at Hbs
                simp only [boolNumber, ite_eq_left hc]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeBoolOr` computes its stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeBoolOr_minimal
    [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeBoolOr
      (binaryStackMinimal (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0))) := by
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
              wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 0)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 0) = 0 := by word
                rw [h1] at Hbs
                simp only [boolNumber, ite_eq_right hc]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
            · have hc : a ≠ 0 ∨ b ≠ 0 := by
                exact Or.inl (by rw [← Hn1]; intro h; apply Hif; word)
              wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
                (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
              iapply HΦ
              isplitr
              · ipureintro; rfl
              · iExactEq Hd
                have h1 : sint.Z (W64 1) = 1 := by word
                rw [h1] at Hbs
                simp only [boolNumber, ite_eq_left hc]
                rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : a ≠ 0 ∨ b ≠ 0 := by
              exact Or.inr (by rw [← Hn0]; intro h; apply Hif; word)
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) (W64 1)
              (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              have h1 : sint.Z (W64 1) = 1 := by word
              rw [h1] at Hbs
              simp only [boolNumber, ite_eq_left hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeMin` computes its stack function with the operands read minimally, with MINIMALDATA
on. -/
theorem stackHandler_opcodeMin_minimal
    [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeMin
      (binaryStackMinimal (fun a b => if a < b then a else b)) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) n1
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn1] at Hbs
              simp only [ite_eq_left hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a < b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) n0
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn0] at Hbs
              simp only [ite_eq_right hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeMax` computes its stack function with the operands read minimally, with MINIMALDATA
on. -/
theorem stackHandler_opcodeMax_minimal
    [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeMax
      (binaryStackMinimal (fun a b => if a > b then a else b)) := by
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
          have ha' : -2 ^ 31 < sint.Z n1 ∧ sint.Z n1 < 2 ^ 31 := by
            rw [Hn1]; exact abs_lt.mp ha
          have hb' : -2 ^ 31 < sint.Z n0 ∧ sint.Z n0 < 2 ^ 31 := by
            rw [Hn0]; exact abs_lt.mp hb
          wp_auto
          wp_if_destruct
          · have hc : a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) n1
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn1] at Hbs
              simp only [ite_eq_left hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
          · have hc : ¬ a > b := by
              rw [← Hn1, ← Hn0]; exact Hif
            wp_apply wpPushInt (dstackRef vm) true (rest'.map ofU8) n0
              (by omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
            iapply HΦ
            isplitr
            · ipureintro; rfl
            · iExactEq Hd
              rw [Hn0] at Hbs
              simp only [ite_eq_right hc]
              rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeSub` is accept-only for `OP_SUB` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeSub_minimal
    [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeSub (· = W8 0x94) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeSub_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeSub` is accept-only for `OP_SUB` whatever the MINIMALDATA flag. -/
theorem refines_opcodeSub_strict
    [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeSub (· = W8 0x94) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeSub I X) (refines_opcodeSub_minimal I X)

/-- `opcodeLessThan` is accept-only for `OP_LESSTHAN` with MINIMALDATA on: it returns nil only
with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeLessThan_minimal
    [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeLessThan (· = W8 0x9f) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeLessThan_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeLessThan` is accept-only for `OP_LESSTHAN` whatever the MINIMALDATA flag. -/
theorem refines_opcodeLessThan_strict
    [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeLessThan (· = W8 0x9f) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeLessThan I X) (refines_opcodeLessThan_minimal I X)

/-- `opcodeGreaterThan` is accept-only for `OP_GREATERTHAN` with MINIMALDATA on: it returns nil
only with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeGreaterThan_minimal
    [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeGreaterThan (· = W8 0xa0) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeGreaterThan_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeGreaterThan` is accept-only for `OP_GREATERTHAN` whatever the MINIMALDATA flag. -/
theorem refines_opcodeGreaterThan_strict
    [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeGreaterThan (· = W8 0xa0) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeGreaterThan I X)
      (refines_opcodeGreaterThan_minimal I X)

/-- `opcodeLessThanOrEqual` is accept-only for `OP_LESSTHANOREQUAL` with MINIMALDATA on: it
returns nil only with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeLessThanOrEqual_minimal
    [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeLessThanOrEqual (· = W8 0xa1) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeLessThanOrEqual_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeLessThanOrEqual` is accept-only for `OP_LESSTHANOREQUAL` whatever the MINIMALDATA
flag. -/
theorem refines_opcodeLessThanOrEqual_strict
    [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeLessThanOrEqual (· = W8 0xa1) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeLessThanOrEqual I X)
      (refines_opcodeLessThanOrEqual_minimal I X)

/-- `opcodeGreaterThanOrEqual` is accept-only for `OP_GREATERTHANOREQUAL` with MINIMALDATA on:
it returns nil only with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeGreaterThanOrEqual_minimal
    [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual [] txscript.v2.opcodeGreaterThanOrEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeGreaterThanOrEqual (· = W8 0xa2) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeGreaterThanOrEqual_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeGreaterThanOrEqual` is accept-only for `OP_GREATERTHANOREQUAL` whatever the
MINIMALDATA flag. -/
theorem refines_opcodeGreaterThanOrEqual_strict
    [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual [] txscript.v2.opcodeGreaterThanOrEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeGreaterThanOrEqual (· = W8 0xa2) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeGreaterThanOrEqual I X)
      (refines_opcodeGreaterThanOrEqual_minimal I X)

/-- `opcodeNumEqual` is accept-only for `OP_NUMEQUAL` with MINIMALDATA on: it returns nil only
with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeNumEqual_minimal
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeNumEqual (· = W8 0x9c) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeNumEqual_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      change execute ctx data nextByte (Opcode.numEqual false) s = _
      rw [execute_numEqual_false]; exact binary_eq_liftStack _ s)

/-- `opcodeNumEqual` is accept-only for `OP_NUMEQUAL` whatever the MINIMALDATA flag. -/
theorem refines_opcodeNumEqual_strict
    [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeNumEqual (· = W8 0x9c) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeNumEqual I X) (refines_opcodeNumEqual_minimal I X)

/-- `opcodeNumNotEqual` is accept-only for `OP_NUMNOTEQUAL` with MINIMALDATA on: it returns nil
only with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeNumNotEqual_minimal
    [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeNumNotEqual (· = W8 0x9e) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeNumNotEqual_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeNumNotEqual` is accept-only for `OP_NUMNOTEQUAL` whatever the MINIMALDATA flag. -/
theorem refines_opcodeNumNotEqual_strict
    [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeNumNotEqual (· = W8 0x9e) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeNumNotEqual I X)
      (refines_opcodeNumNotEqual_minimal I X)

/-- `opcodeBoolAnd` is accept-only for `OP_BOOLAND` with MINIMALDATA on: it returns nil only
with the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeBoolAnd_minimal
    [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeBoolAnd (· = W8 0x9a) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeBoolAnd_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeBoolAnd` is accept-only for `OP_BOOLAND` whatever the MINIMALDATA flag. -/
theorem refines_opcodeBoolAnd_strict
    [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeBoolAnd (· = W8 0x9a) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeBoolAnd I X) (refines_opcodeBoolAnd_minimal I X)

/-- `opcodeBoolOr` is accept-only for `OP_BOOLOR` with MINIMALDATA on: it returns nil only with
the rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeBoolOr_minimal
    [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeBoolOr (· = W8 0x9b) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeBoolOr_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeBoolOr` is accept-only for `OP_BOOLOR` whatever the MINIMALDATA flag. -/
theorem refines_opcodeBoolOr_strict
    [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeBoolOr (· = W8 0x9b) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeBoolOr I X) (refines_opcodeBoolOr_minimal I X)

/-- `opcodeMin` is accept-only for `OP_MIN` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeMin_minimal
    [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeMin (· = W8 0xa3) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeMin_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeMin` is accept-only for `OP_MIN` whatever the MINIMALDATA flag. -/
theorem refines_opcodeMin_strict
    [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeMin (· = W8 0xa3) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeMin I X) (refines_opcodeMin_minimal I X)

/-- `opcodeMax` is accept-only for `OP_MAX` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeMax_minimal
    [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeMax (· = W8 0xa4) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeMax_minimal
    (binaryStackMinimal_stricter _)
    (by intro v hv; subst hv; decide)
    (by
      intro v hv ctx data nextByte s; subst hv
      exact binary_eq_liftStack _ s)

/-- `opcodeMax` is accept-only for `OP_MAX` whatever the MINIMALDATA flag. -/
theorem refines_opcodeMax_strict
    [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeMax (· = W8 0xa4) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeMax I X) (refines_opcodeMax_minimal I X)

end

end TxscriptEngine
end Perennial
