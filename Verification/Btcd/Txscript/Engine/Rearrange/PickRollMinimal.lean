import Txscript.Engine.Rearrange.PickRoll
import Txscript.Engine.LiftMinimal

/-!
  # `OP_PICK` and `OP_ROLL` with MINIMALDATA on

  `PickRoll.lean` proves `opcodePick` and `opcodeRoll` against the rule's
  `pickRollStack` with the data stack's minimal flag clear. With it set,
  `PopInt` reads the index with `ScriptNum.read true 4`, and the handler
  computes `pickRollStackMinimal`, the same function over
  `readNumberMinimal` (`LiftMinimal.lean`); the index is still below
  `2 ^ 31` in magnitude (`abs_lt_of_read_four`), so `Int32` is the identity
  on it. The proofs are those of `PickRoll.lean` with that read.
  `pickRollStackMinimal` is stricter than `pickRollStack`, and the handler
  theorems with the flag set use the accept-only template
  `HandlerRefinesStrict` (`HandlerMinimal.lean`).

  Checked claims:
  * `pickRollStackMinimal_stricter`: the stack function with the minimal
    read is stricter than the rule's.
  * `pickRollStackMinimal_eq_of_isMinimal`: with a minimally encoded index
    it is the rule's.
  * `stackHandler_opcodePick_minimal`, `stackHandler_opcodeRoll_minimal`:
    with the flag set, the handlers compute `pickRollStackMinimal`.
  * `refines_opcodePick_minimal` (`0x79`), `refines_opcodeRoll_minimal`
    (`0x7a`): accept-only under `dstackMinimal = true`.
  * `refines_opcodePick_strict`, `refines_opcodeRoll_strict`: accept-only
    with no minimal-data cover.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute pickOrRoll readNumber)

namespace TxscriptEngine

/-- The stack function of `OP_PICK` (`roll = false`) and `OP_ROLL`
(`roll = true`) with the index read minimally. -/
def pickRollStackMinimal (roll : Bool) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | x :: y :: rest => do
    let n ← readNumberMinimal x
    let below := y :: rest
    if n < 0 then .error .invalidStackOperation else
    match below[n.toNat]? with
    | none => .error .invalidStackOperation
    | some item => .ok (item :: (if roll then below.eraseIdx n.toNat else below))
  | _ => .error .invalidStackOperation

/-- `OP_PICK`/`OP_ROLL`'s stack function with the minimal read is stricter
than the rule's. -/
theorem pickRollStackMinimal_stricter (roll : Bool) :
    StackStricter (pickRollStackMinimal roll) (pickRollStack roll) := by
  intro st st' h
  rcases st with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · cases h
  · cases h
  · unfold pickRollStackMinimal at h
    unfold pickRollStack
    cases hx : readNumberMinimal x with
    | error e => simp only [hx, bind, Except.bind] at h; cases h
    | ok n =>
      simp only [hx, bind, Except.bind] at h
      simp only [readNumber_of_readNumberMinimal hx, bind, Except.bind]
      exact h

/-- With a minimally encoded index, `OP_PICK`/`OP_ROLL`'s stack function with
the minimal read is the rule's. -/
theorem pickRollStackMinimal_eq_of_isMinimal (roll : Bool) (x y : List UInt8)
    (rest : List (List UInt8)) (hx : _root_.BtcVerified.Script.ScriptNum.IsMinimal x = true) :
    pickRollStackMinimal roll (x :: y :: rest) = pickRollStack roll (x :: y :: rest) := by
  simp only [pickRollStackMinimal, pickRollStack, readNumberMinimal_eq_of_isMinimal hx]
  cases readNumber x <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

/-- `opcodePick` computes `OP_PICK`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodePick_minimal
    [FuncUnfold txscript.v2.opcodePick [] txscript.v2.opcodePick.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodePick (pickRollStackMinimal false) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) true (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold pickRollStackMinimal StackPost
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
    cases hread : _root_.BtcVerified.Script.ScriptNum.read true 4 x with
    | none =>
      rw [hread] at Hres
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
      | cons y rest' =>
        have hr : readNumberMinimal x = .error .invalidNumber := by simp [readNumberMinimal, hread]
        simp only [hr, bind, Except.bind]
        isplitr
        · ipureintro; exact Herr
        · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_read_four hread
      wp_auto
      wp_apply wpPtrInt32 val_ptr n $$ [$val] as %r ⟨-, %Hr⟩
      have hrk : sint.Z r = k := by rw [Hr, Hn]; rw [abs_lt] at hk; omega
      wp_apply wpPickN (dstackRef vm) true (rest.map ofU8) r
        (by simp only [List.length_map]; simp at hsmall; omega) $$ [$Hd] as %err Hpost
      iapply HΦ
      cases rest with
      | nil =>
        have hnone : stackItem ([] : List (List w8)) r = none := by
          simp [stackItem]
        simp only [List.map_nil, hnone]
        icases Hpost with ⟨%Herr, Hd⟩
        isplitr
        · ipureintro; subst Herr; exact stackError_ne_nil _
        · iexists _; iexact Hd
      | cons y rest' =>
        have hr : readNumberMinimal x = .ok k := by simp [readNumberMinimal, hread]
        simp only [hr, bind, Except.bind]
        by_cases hneg : k < 0
        · have hnone : stackItem ((y :: rest').map ofU8) r = none := by
            simp only [stackItem, hrk, show ¬ (0 ≤ k) by omega, ↓reduceIte]
          simp only [hnone, hneg, ↓reduceIte]
          icases Hpost with ⟨%Herr, Hd⟩
          isplitr
          · ipureintro; subst Herr; exact stackError_ne_nil _
          · iexists _; iexact Hd
        · have hitem : stackItem ((y :: rest').map ofU8) r =
              ((y :: rest')[k.toNat]?).map ofU8 := by
            simp only [stackItem, hrk, List.getElem?_map, show 0 ≤ k by omega, ↓reduceIte]
          simp only [hitem, hneg, ↓reduceIte]
          cases hget : (y :: rest')[k.toNat]? with
          | none =>
            simp only [Option.map_none]
            icases Hpost with ⟨%Herr, Hd⟩
            isplitr
            · ipureintro; subst Herr; exact stackError_ne_nil _
            · iexists _; iexact Hd
          | some item =>
            simp only [Option.map_some]
            icases Hpost with ⟨%Herr, Hd⟩
            isplitr
            · ipureintro; exact Herr
            · iExactEq Hd; simp

/-- `opcodeRoll` computes `OP_ROLL`'s stack function with the operands read minimally, with
MINIMALDATA on. -/
theorem stackHandler_opcodeRoll_minimal
    [FuncUnfold txscript.v2.opcodeRoll [] txscript.v2.opcodeRoll.impl] :
    StackHandler (GF := GF) (· = true) txscript.v2.opcodeRoll (pickRollStackMinimal true) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) true (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold pickRollStackMinimal StackPost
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
    cases hread : _root_.BtcVerified.Script.ScriptNum.read true 4 x with
    | none =>
      rw [hread] at Hres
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
      | cons y rest' =>
        have hr : readNumberMinimal x = .error .invalidNumber := by simp [readNumberMinimal, hread]
        simp only [hr, bind, Except.bind]
        isplitr
        · ipureintro; exact Herr
        · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_read_four hread
      wp_auto
      wp_apply wpPtrInt32 val_ptr n $$ [$val] as %r ⟨-, %Hr⟩
      have hrk : sint.Z r = k := by rw [Hr, Hn]; rw [abs_lt] at hk; omega
      wp_apply wpRollN (dstackRef vm) true (rest.map ofU8) r
        (by simp only [List.length_map]; simp at hsmall; omega) $$ [$Hd] as %err Hpost
      iapply HΦ
      cases rest with
      | nil =>
        have hnone : stackItem ([] : List (List w8)) r = none := by
          simp [stackItem]
        simp only [List.map_nil, hnone]
        icases Hpost with ⟨%Herr, Hd⟩
        isplitr
        · ipureintro; subst Herr; exact stackError_ne_nil _
        · iexists _; iexact Hd
      | cons y rest' =>
        have hr : readNumberMinimal x = .ok k := by simp [readNumberMinimal, hread]
        simp only [hr, bind, Except.bind]
        by_cases hneg : k < 0
        · have hnone : stackItem ((y :: rest').map ofU8) r = none := by
            simp only [stackItem, hrk, show ¬ (0 ≤ k) by omega, ↓reduceIte]
          simp only [hnone, hneg, ↓reduceIte]
          icases Hpost with ⟨%Herr, Hd⟩
          isplitr
          · ipureintro; subst Herr; exact stackError_ne_nil _
          · iexists _; iexact Hd
        · have hitem : stackItem ((y :: rest').map ofU8) r =
              ((y :: rest')[k.toNat]?).map ofU8 := by
            simp only [stackItem, hrk, List.getElem?_map, show 0 ≤ k by omega, ↓reduceIte]
          simp only [hitem, hneg, ↓reduceIte]
          cases hget : (y :: rest')[k.toNat]? with
          | none =>
            simp only [Option.map_none]
            icases Hpost with ⟨%Herr, Hd⟩
            isplitr
            · ipureintro; subst Herr; exact stackError_ne_nil _
            · iexists _; iexact Hd
          | some item =>
            simp only [Option.map_some]
            icases Hpost with ⟨%Herr, Hd⟩
            isplitr
            · ipureintro; exact Herr
            · iExactEq Hd; rw [hrk, List.eraseIdx_map, List.map_cons]

/-- `opcodePick` is accept-only for `OP_PICK` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodePick_minimal [FuncUnfold txscript.v2.opcodePick
    [] txscript.v2.opcodePick.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodePick (· = W8 0x79) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodePick_minimal
    (pickRollStackMinimal_stricter false)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact pickOrRoll_eq_liftStack false s)

/-- `opcodePick` is accept-only for `OP_PICK` whatever the MINIMALDATA flag. -/
theorem refines_opcodePick_strict [FuncUnfold txscript.v2.opcodePick [] txscript.v2.opcodePick.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodePick (· = W8 0x79) :=
  HandlerRefinesStrict.of_minimal (refines_opcodePick I X) (refines_opcodePick_minimal I X)

/-- `opcodeRoll` is accept-only for `OP_ROLL` with MINIMALDATA on: it returns nil only with the
rule's result, and an error whenever the rule fails. -/
theorem refines_opcodeRoll_minimal [FuncUnfold txscript.v2.opcodeRoll
    [] txscript.v2.opcodeRoll.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true)
      txscript.v2.opcodeRoll (· = W8 0x7a) :=
  refines_of_stackHandler_minimal I X stackHandler_opcodeRoll_minimal
    (pickRollStackMinimal_stricter true)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact pickOrRoll_eq_liftStack true s)

/-- `opcodeRoll` is accept-only for `OP_ROLL` whatever the MINIMALDATA flag. -/
theorem refines_opcodeRoll_strict [FuncUnfold txscript.v2.opcodeRoll [] txscript.v2.opcodeRoll.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeRoll (· = W8 0x7a) :=
  HandlerRefinesStrict.of_minimal (refines_opcodeRoll I X) (refines_opcodeRoll_minimal I X)


end

end TxscriptEngine
end Perennial
