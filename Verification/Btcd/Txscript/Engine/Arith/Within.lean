import Txscript.Engine.Numeric

/-!
  # `OP_WITHIN`

  `opcodeWithin` pops `maxVal` (the top), `minVal` and `x` with `PopInt` and
  pushes `1` when `x >= minVal && x < maxVal` and `0` otherwise. The Lean
  rule `within` takes `high :: low :: x :: rest` and pushes
  `encodeBool (low ≤ x ∧ x < high)`; `withinStack` is that rule as a stack
  function and `within_eq_liftStack` its `liftStack` equation. The cover is
  `dstackMinimal = false`, as for the other numeric handlers.

  Snapshot bodies unfolded: `opcodeWithin`; through the stack triples
  `stack.PopInt` and `stack.PushInt`.

  Checked claims:
  * `within_eq_liftStack`: the Lean rule is `liftStack` of `withinStack`.
  * `stackHandler_opcodeWithin`, `refines_opcodeWithin`: `OP_WITHIN`
    (`0xa5`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute within readNumber encodeBool)

namespace TxscriptEngine

/-- The Script number `1` encodes as the Boolean `true`'s byte string. -/
theorem encode_one_eq : _root_.BtcVerified.Script.ScriptNum.encode 1 = encodeBool true := by
  simp [_root_.BtcVerified.Script.ScriptNum.encode,
    _root_.BtcVerified.Script.ScriptNum.magnitudeBytes, encodeBool]

/-- The stack function of `OP_WITHIN`. -/
def withinStack (st : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  match st with
  | high :: low :: x :: rest =>
    match readNumber x, readNumber low, readNumber high with
    | .ok a, .ok b, .ok c => .ok (encodeBool (decide (b ≤ a ∧ a < c)) :: rest)
    | .error e, _, _ => .error e
    | .ok _, .error e, _ => .error e
    | .ok _, .ok _, .error e => .error e
  | _ => .error .invalidStackOperation

/-- `OP_WITHIN` is `liftStack` of its stack function. -/
theorem within_eq_liftStack (s : ExecState) : within s = liftStack withinStack s := by
  unfold within liftStack withinStack
  rcases s.stack with _ | ⟨high, _ | ⟨low, _ | ⟨x, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only
    cases readNumber x <;> cases readNumber low <;> cases readNumber high <;> rfl

/-- `OP_WITHIN` fails on fewer than three items. -/
theorem withinStack_error_short {st : List (List UInt8)} (h : st.length < 3) :
    ∃ e, withinStack st = .error e := by
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exfalso; simp only [List.length_cons] at h; omega

/-- `OP_WITHIN` fails when the top operand does not decode. -/
theorem withinStack_error_high (h : List UInt8) (rest : List (List UInt8)) {e : ScriptError}
    (he : readNumber h = .error e) : ∃ e', withinStack (h :: rest) = .error e' := by
  rcases rest with _ | ⟨l, _ | ⟨x, rest⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · unfold withinStack
    simp only [he]
    cases readNumber x <;> cases readNumber l <;> exact ⟨_, rfl⟩

/-- `OP_WITHIN` fails when the middle operand does not decode. -/
theorem withinStack_error_low (h l : List UInt8) (rest : List (List UInt8)) {e : ScriptError}
    (he : readNumber l = .error e) : ∃ e', withinStack (h :: l :: rest) = .error e' := by
  rcases rest with _ | ⟨x, rest⟩
  · exact ⟨_, rfl⟩
  · unfold withinStack
    simp only [he]
    cases readNumber x <;> cases readNumber h <;> exact ⟨_, rfl⟩

/-- `OP_WITHIN` fails when the lowest operand does not decode. -/
theorem withinStack_error_x (h l x : List UInt8) (rest : List (List UInt8)) {e : ScriptError}
    (he : readNumber x = .error e) : ∃ e', withinStack (h :: l :: x :: rest) = .error e' := by
  unfold withinStack
  simp only [he]
  exact ⟨_, rfl⟩

/-- `OP_WITHIN` on three decoded operands. -/
theorem withinStack_ok (h l x : List UInt8) (rest : List (List UInt8)) {a b c : Int}
    (hx : readNumber x = .ok a) (hl : readNumber l = .ok b) (hh : readNumber h = .ok c) :
    withinStack (h :: l :: x :: rest) = .ok (encodeBool (decide (b ≤ a ∧ a < c)) :: rest) := by
  unfold withinStack
  simp only [hx, hl, hh]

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

/-- `opcodeWithin` computes `OP_WITHIN`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcodeWithin
    [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeWithin withinStack := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    obtain ⟨e', he'⟩ := withinStack_error_short (st := []) (by simp)
    simp only [he']
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons h rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    have hsmall' : rest.length < 2 ^ 30 := by simp at hsmall; omega
    cases hreadh : _root_.BtcVerified.Script.ScriptNum.read false 4 h with
    | none =>
      rw [hreadh] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      have hr : readNumber h = .error .invalidNumber := by simp [readNumber, hreadh]
      obtain ⟨e', he'⟩ := withinStack_error_high h rest hr
      simp only [he']
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd
    | some c =>
      rw [hreadh] at Hres
      obtain ⟨rfl, Hn0⟩ := Hres
      have hrh : readNumber h = .ok c := by simp [readNumber, hreadh]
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
        obtain ⟨e', he'⟩ := withinStack_error_short (st := [h]) (by simp)
        simp only [he']
        isplitr
        · ipureintro; exact stackError_ne_nil _
        · iexists _; iexact Hd
      | cons l rest2 =>
        simp only [List.map_cons]
        icases Hpost with ⟨%Hres, Hd⟩
        simp only [toU8_ofU8] at Hres
        have hsmall2 : rest2.length < 2 ^ 30 := by simp at hsmall'; omega
        cases hreadl : _root_.BtcVerified.Script.ScriptNum.read false 4 l with
        | none =>
          rw [hreadl] at Hres
          obtain ⟨rfl, Herr⟩ := Hres
          cases err
          all_goals first | exact absurd rfl Herr | skip
          wp_auto
          iapply HΦ
          have hr : readNumber l = .error .invalidNumber := by simp [readNumber, hreadl]
          obtain ⟨e', he'⟩ := withinStack_error_low h l rest2 hr
          simp only [he']
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
        | some b =>
          rw [hreadl] at Hres
          obtain ⟨rfl, Hn1⟩ := Hres
          have hrl : readNumber l = .ok b := by simp [readNumber, hreadl]
          wp_auto
          wp_apply wpPopInt (dstackRef vm) false (rest2.map ofU8)
            (by simp only [List.length_map]; omega) $$ [$Hd] as %n2 %err Hpost
          cases rest2 with
          | nil =>
            simp only [List.map_nil]
            icases Hpost with ⟨%Herr, Hd⟩
            obtain ⟨rfl, rfl⟩ := Herr
            simp only [stackError]
            wp_auto
            iapply HΦ
            obtain ⟨e', he'⟩ := withinStack_error_short (st := [h, l]) (by simp)
            simp only [he']
            isplitr
            · ipureintro; exact stackError_ne_nil _
            · iexists _; iexact Hd
          | cons x rest3 =>
            simp only [List.map_cons]
            icases Hpost with ⟨%Hres, Hd⟩
            simp only [toU8_ofU8] at Hres
            cases hreadx : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
            | none =>
              rw [hreadx] at Hres
              obtain ⟨rfl, Herr⟩ := Hres
              cases err
              all_goals first | exact absurd rfl Herr | skip
              wp_auto
              iapply HΦ
              have hr : readNumber x = .error .invalidNumber := by simp [readNumber, hreadx]
              obtain ⟨e', he'⟩ := withinStack_error_x h l x rest3 hr
              simp only [he']
              isplitr
              · ipureintro; exact Herr
              · iexists _; iexact Hd
            | some a =>
              rw [hreadx] at Hres
              obtain ⟨rfl, Hn2⟩ := Hres
              have hrx : readNumber x = .ok a := by simp [readNumber, hreadx]
              simp only [withinStack_ok h l x rest3 hrx hrl hrh]
              wp_auto
              wp_if_destruct
              · wp_if_destruct
                · have hc : b ≤ a ∧ a < c := ⟨by rw [← Hn1, ← Hn2]; exact ‹sint.Z n1 ≤ sint.Z n2›,
                    by rw [← Hn2, ← Hn0]; exact Hif⟩
                  wp_apply wpPushInt (dstackRef vm) false (rest3.map ofU8) (W64 1)
                    (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
                  iapply HΦ
                  isplitr
                  · ipureintro; rfl
                  · iExactEq Hd
                    have h1 : sint.Z (W64 1) = 1 := by word
                    have e1 : _root_.BtcVerified.Script.ScriptNum.encode 1 = encodeBool true :=
    encode_one_eq
                    rw [h1, e1] at Hbs
                    rw [decide_eq_true hc]
                    rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
                · have hc : ¬ (b ≤ a ∧ a < c) := fun ⟨_, h2⟩ => Hif (by rw [Hn2, Hn0]; exact h2)
                  wp_apply wpPushInt (dstackRef vm) false (rest3.map ofU8) (W64 0)
                    (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
                  iapply HΦ
                  isplitr
                  · ipureintro; rfl
                  · iExactEq Hd
                    have h1 : sint.Z (W64 0) = 0 := by word
                    have e1 : _root_.BtcVerified.Script.ScriptNum.encode 0 = encodeBool false := by
                      simp [encodeBool]
                    rw [h1, e1] at Hbs
                    rw [decide_eq_false hc]
                    rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]
              · have hc : ¬ (b ≤ a ∧ a < c) := fun ⟨h1, _⟩ => Hif (by rw [Hn1, Hn2]; exact h1)
                wp_apply wpPushInt (dstackRef vm) false (rest3.map ofU8) (W64 0)
                  (by simp [sint.Z]) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
                iapply HΦ
                isplitr
                · ipureintro; rfl
                · iExactEq Hd
                  have h1 : sint.Z (W64 0) = 0 := by word
                  have e1 : _root_.BtcVerified.Script.ScriptNum.encode 0 = encodeBool false := by
                    simp [encodeBool]
                  rw [h1, e1] at Hbs
                  rw [decide_eq_false hc]
                  rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeWithin` refines `OP_WITHIN` with MINIMALDATA off. -/
theorem refines_opcodeWithin
    [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeWithin
      (· = W8 0xa5) :=
  refines_of_stackHandler I X stackHandler_opcodeWithin
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact within_eq_liftStack s)

end

end TxscriptEngine
end Perennial
