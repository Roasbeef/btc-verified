import Txscript.Engine.Arith.Within
import Txscript.Engine.LiftMinimal

/-!
  # `OP_WITHIN` with MINIMALDATA on

  `Within.lean` proves `opcodeWithin` against the rule's `withinStack` with
  the data stack's minimal flag clear. With it set, `PopInt` reads the three
  operands with `ScriptNum.read true 4`, and the handler computes
  `withinStackMinimal`, the same function over `readNumberMinimal`
  (`LiftMinimal.lean`). The proof is that of `Within.lean` with that read.
  `withinStackMinimal` is stricter than `withinStack`, and the handler
  theorems with the flag set use the accept-only template
  `HandlerRefinesStrict` (`HandlerMinimal.lean`).

  Checked claims:
  * `withinStackMinimal_error_short`, `withinStackMinimal_error_high`,
    `withinStackMinimal_error_low`, `withinStackMinimal_error_x`,
    `withinStackMinimal_ok`: the failure and success cases of the stack
    function with the minimal read.
  * `withinStackMinimal_stricter`: it is stricter than the rule's.
  * `stackHandler_opcodeWithin_minimal`: with the flag set, the handler
    computes `withinStackMinimal`.
  * `refines_opcodeWithin_minimal`, `refines_opcodeWithin_strict`:
    accept-only for `0xa5` under `dstackMinimal = true`, and with no
    minimal-data cover.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute within readNumber encodeBool)

namespace TxscriptEngine

/-- The stack function of `OP_WITHIN` with the operands read minimally. -/
def withinStackMinimal (st : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  match st with
  | high :: low :: x :: rest =>
    match readNumberMinimal x, readNumberMinimal low, readNumberMinimal high with
    | .ok a, .ok b, .ok c => .ok (encodeBool (decide (b ≤ a ∧ a < c)) :: rest)
    | .error e, _, _ => .error e
    | .ok _, .error e, _ => .error e
    | .ok _, .ok _, .error e => .error e
  | _ => .error .invalidStackOperation

/-- With the minimal read, `OP_WITHIN` fails on fewer than three items. -/
theorem withinStackMinimal_error_short {st : List (List UInt8)} (h : st.length < 3) :
    ∃ e, withinStackMinimal st = .error e := by
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exfalso; simp only [List.length_cons] at h; omega

/-- With the minimal read, `OP_WITHIN` fails when the top operand does not decode. -/
theorem withinStackMinimal_error_high (h : List UInt8) (rest : List (List UInt8)) {e : ScriptError}
    (he : readNumberMinimal h = .error e) : ∃ e', withinStackMinimal (h :: rest) = .error e' := by
  rcases rest with _ | ⟨l, _ | ⟨x, rest⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · unfold withinStackMinimal
    simp only [he]
    cases readNumberMinimal x <;> cases readNumberMinimal l <;> exact ⟨_, rfl⟩

/-- With the minimal read, `OP_WITHIN` fails when the middle operand does not decode. -/
theorem withinStackMinimal_error_low (h l : List UInt8) (rest : List (List UInt8)) {e : ScriptError}
    (he : readNumberMinimal l = .error e) : ∃ e', withinStackMinimal
        (h :: l :: rest) = .error e' := by
  rcases rest with _ | ⟨x, rest⟩
  · exact ⟨_, rfl⟩
  · unfold withinStackMinimal
    simp only [he]
    cases readNumberMinimal x <;> cases readNumberMinimal h <;> exact ⟨_, rfl⟩

/-- With the minimal read, `OP_WITHIN` fails when the lowest operand does not decode. -/
theorem withinStackMinimal_error_x (h l x : List UInt8) (rest : List (List UInt8)) {e : ScriptError}
    (he : readNumberMinimal x = .error e) : ∃ e', withinStackMinimal
        (h :: l :: x :: rest) = .error e' := by
  unfold withinStackMinimal
  simp only [he]
  exact ⟨_, rfl⟩

/-- With the minimal read, `OP_WITHIN` on three decoded operands. -/
theorem withinStackMinimal_ok (h l x : List UInt8) (rest : List (List UInt8)) {a b c : Int}
    (hx : readNumberMinimal x = .ok a) (hl : readNumberMinimal l = .ok b)
        (hh : readNumberMinimal h = .ok c) :
    withinStackMinimal (h :: l :: x :: rest) = .ok (encodeBool (decide
        (b ≤ a ∧ a < c)) :: rest) := by
  unfold withinStackMinimal
  simp only [hx, hl, hh]

/-- `OP_WITHIN`'s stack function with the minimal read is stricter than the
rule's. -/
theorem withinStackMinimal_stricter : StackStricter withinStackMinimal withinStack := by
  intro st st' h
  rcases st with _ | ⟨high, _ | ⟨low, _ | ⟨x, rest⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · unfold withinStackMinimal at h
    cases hx : readNumberMinimal x <;> cases hl : readNumberMinimal low <;>
      cases hh : readNumberMinimal high <;> simp only [hx, hl, hh] at h <;> cases h
    exact withinStack_ok high low x rest (readNumber_of_readNumberMinimal hx)
      (readNumber_of_readNumberMinimal hl) (readNumber_of_readNumberMinimal hh)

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

/-- With MINIMALDATA on, `opcodeWithin` computes `withinStackMinimal`. -/
theorem stackHandler_opcodeWithin_minimal
    [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeWithin withinStackMinimal := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) true (st.map ofU8) (by simp only [List.length_map]; omega)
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
    obtain ⟨e', he'⟩ := withinStackMinimal_error_short (st := []) (by simp)
    simp only [he']
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons h rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    have hsmall' : rest.length < 2 ^ 30 := by simp at hsmall; omega
    cases hreadh : _root_.BtcVerified.Script.ScriptNum.read true 4 h with
    | none =>
      rw [hreadh] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      have hr : readNumberMinimal h = .error .invalidNumber := by simp [readNumberMinimal, hreadh]
      obtain ⟨e', he'⟩ := withinStackMinimal_error_high h rest hr
      simp only [he']
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd
    | some c =>
      rw [hreadh] at Hres
      obtain ⟨rfl, Hn0⟩ := Hres
      have hrh : readNumberMinimal h = .ok c := by simp [readNumberMinimal, hreadh]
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
        obtain ⟨e', he'⟩ := withinStackMinimal_error_short (st := [h]) (by simp)
        simp only [he']
        isplitr
        · ipureintro; exact stackError_ne_nil _
        · iexists _; iexact Hd
      | cons l rest2 =>
        simp only [List.map_cons]
        icases Hpost with ⟨%Hres, Hd⟩
        simp only [toU8_ofU8] at Hres
        have hsmall2 : rest2.length < 2 ^ 30 := by simp at hsmall'; omega
        cases hreadl : _root_.BtcVerified.Script.ScriptNum.read true 4 l with
        | none =>
          rw [hreadl] at Hres
          obtain ⟨rfl, Herr⟩ := Hres
          cases err
          all_goals first | exact absurd rfl Herr | skip
          wp_auto
          iapply HΦ
          have hr : readNumberMinimal l = .error .invalidNumber := by simp
              [readNumberMinimal, hreadl]
          obtain ⟨e', he'⟩ := withinStackMinimal_error_low h l rest2 hr
          simp only [he']
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
        | some b =>
          rw [hreadl] at Hres
          obtain ⟨rfl, Hn1⟩ := Hres
          have hrl : readNumberMinimal l = .ok b := by simp [readNumberMinimal, hreadl]
          wp_auto
          wp_apply wpPopInt (dstackRef vm) true (rest2.map ofU8)
            (by simp only [List.length_map]; omega) $$ [$Hd] as %n2 %err Hpost
          cases rest2 with
          | nil =>
            simp only [List.map_nil]
            icases Hpost with ⟨%Herr, Hd⟩
            obtain ⟨rfl, rfl⟩ := Herr
            simp only [stackError]
            wp_auto
            iapply HΦ
            obtain ⟨e', he'⟩ := withinStackMinimal_error_short (st := [h, l]) (by simp)
            simp only [he']
            isplitr
            · ipureintro; exact stackError_ne_nil _
            · iexists _; iexact Hd
          | cons x rest3 =>
            simp only [List.map_cons]
            icases Hpost with ⟨%Hres, Hd⟩
            simp only [toU8_ofU8] at Hres
            cases hreadx : _root_.BtcVerified.Script.ScriptNum.read true 4 x with
            | none =>
              rw [hreadx] at Hres
              obtain ⟨rfl, Herr⟩ := Hres
              cases err
              all_goals first | exact absurd rfl Herr | skip
              wp_auto
              iapply HΦ
              have hr : readNumberMinimal x = .error .invalidNumber := by simp
                  [readNumberMinimal, hreadx]
              obtain ⟨e', he'⟩ := withinStackMinimal_error_x h l x rest3 hr
              simp only [he']
              isplitr
              · ipureintro; exact Herr
              · iexists _; iexact Hd
            | some a =>
              rw [hreadx] at Hres
              obtain ⟨rfl, Hn2⟩ := Hres
              have hrx : readNumberMinimal x = .ok a := by simp [readNumberMinimal, hreadx]
              simp only [withinStackMinimal_ok h l x rest3 hrx hrl hrh]
              wp_auto
              wp_if_destruct
              · wp_if_destruct
                · have hc : b ≤ a ∧ a < c := ⟨by rw [← Hn1, ← Hn2]; exact ‹sint.Z n1 ≤ sint.Z n2›,
                    by rw [← Hn2, ← Hn0]; exact Hif⟩
                  wp_apply wpPushInt (dstackRef vm) true (rest3.map ofU8) (W64 1)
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
                  wp_apply wpPushInt (dstackRef vm) true (rest3.map ofU8) (W64 0)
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
                wp_apply wpPushInt (dstackRef vm) true (rest3.map ofU8) (W64 0)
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

/-- `opcodeWithin` is accept-only for `OP_WITHIN` with MINIMALDATA on: it
returns nil only with the rule's result, and an error whenever the rule
fails. -/
theorem refines_opcodeWithin_minimal
    [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true) txscript.v2.opcodeWithin
      (· = W8 0xa5) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeWithin_minimal
    withinStackMinimal_stricter
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact within_eq_liftStack s)

/-- `opcodeWithin` is accept-only for `OP_WITHIN` whatever the MINIMALDATA
flag. -/
theorem refines_opcodeWithin_strict
    [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeWithin (· = W8 0xa5) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeWithin I X) (refines_opcodeWithin_minimal I X)

end

end TxscriptEngine
end Perennial
