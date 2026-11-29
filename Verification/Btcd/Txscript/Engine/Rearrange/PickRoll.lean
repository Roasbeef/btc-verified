import Txscript.Engine.Numeric

/-!
  # `OP_PICK` and `OP_ROLL`

  `opcodePick` pops a number `val` with `PopInt`, returns its error if it
  fails, and otherwise returns `vm.dstack.PickN(val.Int32())`; `opcodeRoll`
  the same with `RollN`. `scriptNum.Int32` clamps to `[-2 ^ 31, 2 ^ 31 - 1]`
  (`wpInt32`); a 4-byte operand is below `2 ^ 31` in magnitude
  (`abs_lt_of_readNumber`), so the clamp is the identity on every operand
  `PopInt` returns. `PickN`/`RollN` then fail on a negative index, as the
  Lean rule does (`n < 0`), and on an index past the remaining stack, as the
  Lean rule's `below[n]? = none` does.

  Both theorems are stated with the data stack's minimal flag off (cover
  `dstackMinimal = false`), the cover of every `PopInt` user (`Numeric.lean`).

  Snapshot bodies unfolded: `opcodePick`, `opcodeRoll` (`Opcode.lean`),
  `scriptNum.Int32` (`Scriptnum.lean`), and through the stack triples
  `stack.{PopInt,PopByteArray,nipN,PickN,PeekByteArray,RollN,PushByteArray}`,
  `MakeScriptNum`, `checkMinimalDataEncoding`, `scriptError`.

  Checked claims:
  * `wpInt32`, `wpPtrInt32`: `scriptNum.Int32` returns the value clamped to
    `int32`, exactly the value below `2 ^ 31` in magnitude.
  * `pickOrRoll_eq_liftStack`: `OP_PICK`/`OP_ROLL` are `liftStack` of
    `pickRollStack`.
  * `stackHandler_opcodePick`, `refines_opcodePick`: `OP_PICK` (`0x79`).
  * `stackHandler_opcodeRoll`, `refines_opcodeRoll`: `OP_ROLL` (`0x7a`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute pickOrRoll readNumber)

namespace TxscriptEngine

/-- The stack function of `OP_PICK` (`roll = false`) and `OP_ROLL`
(`roll = true`). -/
def pickRollStack (roll : Bool) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | x :: y :: rest => do
    let n ← readNumber x
    let below := y :: rest
    if n < 0 then .error .invalidStackOperation else
    match below[n.toNat]? with
    | none => .error .invalidStackOperation
    | some item => .ok (item :: (if roll then below.eraseIdx n.toNat else below))
  | _ => .error .invalidStackOperation

/-- `OP_PICK`/`OP_ROLL` is `liftStack` of `pickRollStack`. -/
theorem pickOrRoll_eq_liftStack (roll : Bool) (s : ExecState) :
    pickOrRoll roll s = liftStack (pickRollStack roll) s := by
  unfold pickOrRoll liftStack pickRollStack
  rcases s.stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  · simp only
    cases readNumber x with
    | error e => rfl
    | ok n =>
      simp only [bind, Except.bind]
      split_ifs <;> cases (y :: rest)[n.toNat]? <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.scriptNum.TypeAssumptions]

/-- `scriptNum.Int32` on `n` returns `n` clamped to `[-2 ^ 31, 2 ^ 31 - 1]`. -/
theorem wpInt32 (n : w64) :
    {{ (True : IProp GF) }}
      (App (Val #(methods txscript.v2.scriptNum.ty go!"Int32" #n)) (Val #()))
    {{ (r : w32), RET #r; ⌜sint.Z r = max (-2 ^ 31) (min (2 ^ 31 - 1) (sint.Z n))⌝ }} := by
  wp_start as -
  wp_auto
  have hmax : sint.Z (W64 2147483647) = 2147483647 := rfl
  have hmin : sint.Z (W64 (-2147483648)) = -2147483648 := rfl
  wp_if_destruct
  · iapply HΦ
    ipureintro
    rw [show sint.Z (W32 2147483647) = 2147483647 from rfl]
    have : sint.Z n < 2 ^ 63 := by word
    omega
  · wp_if_destruct
    · iapply HΦ
      ipureintro
      rw [show sint.Z (W32 (-2147483648)) = -2147483648 from rfl]
      omega
    · rename_i Hhi
      rw [hmax] at Hhi
      rw [hmin] at Hif
      iapply HΦ
      ipureintro
      have h1 : sint.Z (W32 (sint.Z n)) = sint.Z n := by word
      omega

/-- `Int32` called through a pointer `p ↦ n` (as `opcodePick`/`opcodeRoll` do
for `val`) returns what `wpInt32` says and gives back `p ↦ n`. -/
theorem wpPtrInt32 (p : Loc) (n : w64) :
    {{ (p ↦ n : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType txscript.v2.scriptNum.ty) go!"Int32" #p))
        (Val #()))
    {{ (r : w32), RET #r; p ↦ n ∗
        ⌜sint.Z r = max (-2 ^ 31) (min (2 ^ 31 - 1) (sint.Z n))⌝ }} := by
  wp_start as Hp
  wp_auto
  wp_apply wpInt32 n as %r %Hr
  iapply HΦ
  iframe
  ipureintro; exact Hr

variable [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

/-- `opcodePick` computes `OP_PICK`'s stack function, with MINIMALDATA off. -/
theorem stackHandler_opcodePick
    [FuncUnfold txscript.v2.opcodePick [] txscript.v2.opcodePick.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodePick (pickRollStack false) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold pickRollStack StackPost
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
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
        have hr : readNumber x = .error .invalidNumber := by simp [readNumber, hread]
        simp only [hr, bind, Except.bind]
        isplitr
        · ipureintro; exact Herr
        · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_readNumber hread
      wp_auto
      wp_apply wpPtrInt32 val_ptr n $$ [$val] as %r ⟨-, %Hr⟩
      have hrk : sint.Z r = k := by rw [Hr, Hn]; rw [abs_lt] at hk; omega
      wp_apply wpPickN (dstackRef vm) false (rest.map ofU8) r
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
        have hr : readNumber x = .ok k := by simp [readNumber, hread]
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

/-- `opcodePick` refines `OP_PICK` with MINIMALDATA off. -/
theorem refines_opcodePick [FuncUnfold txscript.v2.opcodePick [] txscript.v2.opcodePick.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodePick
      (· = W8 0x79) :=
  refines_of_stackHandler I X stackHandler_opcodePick
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact pickOrRoll_eq_liftStack false s)

/-- `opcodeRoll` computes `OP_ROLL`'s stack function, with MINIMALDATA off. -/
theorem stackHandler_opcodeRoll
    [FuncUnfold txscript.v2.opcodeRoll [] txscript.v2.opcodeRoll.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeRoll (pickRollStack true) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold pickRollStack StackPost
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
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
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
        have hr : readNumber x = .error .invalidNumber := by simp [readNumber, hread]
        simp only [hr, bind, Except.bind]
        isplitr
        · ipureintro; exact Herr
        · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_readNumber hread
      wp_auto
      wp_apply wpPtrInt32 val_ptr n $$ [$val] as %r ⟨-, %Hr⟩
      have hrk : sint.Z r = k := by rw [Hr, Hn]; rw [abs_lt] at hk; omega
      wp_apply wpRollN (dstackRef vm) false (rest.map ofU8) r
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
        have hr : readNumber x = .ok k := by simp [readNumber, hread]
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

/-- `opcodeRoll` refines `OP_ROLL` with MINIMALDATA off. -/
theorem refines_opcodeRoll [FuncUnfold txscript.v2.opcodeRoll [] txscript.v2.opcodeRoll.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeRoll
      (· = W8 0x7a) :=
  refines_of_stackHandler I X stackHandler_opcodeRoll
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact pickOrRoll_eq_liftStack true s)

end

end TxscriptEngine
end Perennial
