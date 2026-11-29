import Txscript.Engine.Numeric

/-!
  # Unary numeric handlers: `OP_1SUB`, `OP_NEGATE`, `OP_ABS`, `OP_NOT`, `OP_0NOTEQUAL`

  Each handler pops a number with `PopInt`, applies a function and pushes
  the result with `PushInt`, exactly as `opcode1Add` (`Numeric.lean`, whose
  proof these follow). The 4-byte operand rule bounds the operand's
  magnitude below `2 ^ 31`, so `m - 1` and `-m` are exact in `int64` and
  never reach `-2 ^ 63`, the one value `PushInt` cannot encode; `abs`,
  `not` and `0notequal` push `m`, `0` or `1`. The cover is
  `dstackMinimal = false`, for the reason given in `Numeric.lean`.

  Snapshot bodies unfolded: `opcode1Sub`, `opcodeNegate`, `opcodeAbs`,
  `opcodeNot`, `opcode0NotEqual`; through the stack triples
  `stack.PopInt`, `stack.PushInt` and the helpers `Numeric.lean` lists.

  Checked claims:
  * `refines_opcode1Sub` (`0x8c`), `refines_opcodeNegate` (`0x8f`),
    `refines_opcodeAbs` (`0x90`), `refines_opcodeNot` (`0x91`),
    `refines_opcode0NotEqual` (`0x92`): the Go handler agrees with the Lean
    `unary` rule, including the error cases.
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

/-- `opcode1Sub` computes `OP_1SUB`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcode1Sub [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcode1Sub (unaryStack (· - 1)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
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
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
      have hk := abs_lt_of_readNumber hread
      have hsum : sint.Z (n - W64 1) = k - 1 := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (n - W64 1)
        (by rw [hsum]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hsum] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]


/-- `opcodeAbs` computes `OP_ABS`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcodeAbs [FuncUnfold txscript.v2.opcodeAbs [] txscript.v2.opcodeAbs.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeAbs (unaryStack (fun n => |n|)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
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
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
      have hk := abs_lt_of_readNumber hread
      have hk' := hk
      rw [abs_lt] at hk'
      wp_auto
      wp_if_destruct
      · have hneg : sint.Z (-n) = -k := by rw [← Hn] at hk' ⊢; word
        have hlt : k < 0 := by
          rw [← Hn]; simpa using ‹sint.Z n < sint.Z (W64 0)›
        wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (-n)
          (by rw [hneg]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          rw [hneg] at Hbs
          rw [abs_of_neg hlt, List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
      · have hge : 0 ≤ k := by
          rw [← Hn]; simpa using ‹¬ sint.Z n < sint.Z (W64 0)›
        wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) n
          (by rw [Hn]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          rw [Hn] at Hbs
          rw [abs_of_nonneg hge, List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode1Sub` refines `OP_1SUB` with MINIMALDATA off. -/
theorem refines_opcode1Sub [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcode1Sub
      (· = W8 0x8c) :=
  refines_of_stackHandler I X stackHandler_opcode1Sub
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)


/-- `opcodeNegate` computes `OP_NEGATE`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcodeNegate
    [FuncUnfold txscript.v2.opcodeNegate [] txscript.v2.opcodeNegate.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeNegate (unaryStack (- ·)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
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
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
      have hk := abs_lt_of_readNumber hread
      have hneg : sint.Z (-n) = -k := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (-n)
        (by rw [hneg]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hneg] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeNot` computes `OP_NOT`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcodeNot [FuncUnfold txscript.v2.opcodeNot [] txscript.v2.opcodeNot.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeNot (unaryStack (fun n => boolNumber (n = 0))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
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
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
        wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (W64 1)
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
        wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (W64 0)
          (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          have h1 : sint.Z (W64 0) = 0 := by word
          rw [h1] at Hbs
          simp only [boolNumber, hc, ite_false]
          rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeNegate` refines `OP_NEGATE` with MINIMALDATA off. -/
theorem refines_opcodeNegate [FuncUnfold txscript.v2.opcodeNegate [] txscript.v2.opcodeNegate.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeNegate
      (· = W8 0x8f) :=
  refines_of_stackHandler I X stackHandler_opcodeNegate
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcodeAbs` refines `OP_ABS` with MINIMALDATA off. -/
theorem refines_opcodeAbs [FuncUnfold txscript.v2.opcodeAbs [] txscript.v2.opcodeAbs.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeAbs
      (· = W8 0x90) :=
  refines_of_stackHandler I X stackHandler_opcodeAbs
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcodeNot` refines `OP_NOT` with MINIMALDATA off. -/
theorem refines_opcodeNot [FuncUnfold txscript.v2.opcodeNot [] txscript.v2.opcodeNot.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeNot
      (· = W8 0x91) :=
  refines_of_stackHandler I X stackHandler_opcodeNot
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcode0NotEqual` computes `OP_0NOTEQUAL`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcode0NotEqual
    [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcode0NotEqual (unaryStack (fun n => boolNumber (n ≠ 0))) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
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
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
        wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (W64 0)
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
        wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (W64 1)
          (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
        iapply HΦ
        isplitr
        · ipureintro; rfl
        · iExactEq Hd
          have h1 : sint.Z (W64 1) = 1 := by word
          rw [h1] at Hbs
          simp only [boolNumber, ne_eq, hc, not_false_eq_true, ite_true]
          rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode0NotEqual` refines `OP_0NOTEQUAL` with MINIMALDATA off. -/
theorem refines_opcode0NotEqual
    [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcode0NotEqual
      (· = W8 0x92) :=
  refines_of_stackHandler I X stackHandler_opcode0NotEqual
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

end
end TxscriptEngine
end Perennial
