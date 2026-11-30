import Txscript.Engine.Lift
import Txscript.Engine.HandlerMinimal

/-!
  # Data-stack handlers with the minimal flag set

  With the data stack's `verifyMinimalData` set, `PopInt` decodes with
  `MakeScriptNum(item, true, 4)`, which is `ScriptNum.read true 4`
  (`wpPopInt`, `wpMakeScriptNum`: both triples hold for either value of the
  flag). The Lean rule reads operands with `ScriptNum.read false 4`
  (`readNumber`), since MINIMALDATA is policy. This module states the
  minimal-encoding read, `readNumberMinimal`, the stack functions of the
  numeric opcodes with it (`unaryStackMinimal`, `binaryStackMinimal`), and
  how they relate to the rule's:

  * a minimal read that succeeds gives the same value as the rule's read,
    and on a minimal encoding the two reads agree;
  * so each stack function with the minimal read is *stricter* than the
    rule's (`StackStricter`): when it succeeds, the rule's succeeds with the
    same stack.

  `refines_of_stackHandler_minimal` lifts a data-stack triple with the flag
  set, whose stack function is stricter than the rule's, to the accept-only
  template `HandlerRefinesStrict` under the cover `dstackMinimal = true`.

  Checked claims:
  * `read_false_of_read_true`, `read_false_of_read`,
    `read_true_eq_of_isMinimal`: a successful minimal read (or a successful
    read under either flag) is a successful plain read of the same value; on
    a minimal encoding the two reads are equal.
  * `readNumber_of_readNumberMinimal`, `readNumberMinimal_eq_of_isMinimal`:
    the same for the 4-byte operand reads.
  * `abs_lt_of_read_four`: a value read from at most four bytes, either way,
    is below `2 ^ 31` in magnitude.
  * `unaryStackMinimal_stricter`, `binaryStackMinimal_stricter`: the numeric
    stack functions with the minimal read are stricter than the rule's.
  * `unaryStackMinimal_eq_of_isMinimal`, `binaryStackMinimal_eq_of_isMinimal`:
    on minimally encoded operands they equal the rule's.
  * `StackStricter.refl`: every stack function is stricter than itself.
  * `refines_of_stackHandler_minimal`: a `StackHandler` triple with the flag
    set, for a stack function stricter than the one `execute` lifts, gives
    `HandlerRefinesStrict` under `dstackMinimal = true`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute readNumber)

namespace TxscriptEngine

/-- A successful read with the minimal-encoding requirement is a successful
read without it, of the same value. -/
theorem read_false_of_read_true {maxLength : Nat} {bytes : List UInt8} {n : Int}
    (h : _root_.BtcVerified.Script.ScriptNum.read true maxLength bytes = some n) :
    _root_.BtcVerified.Script.ScriptNum.read false maxLength bytes = some n := by
  obtain ⟨hl, -, hd⟩ := (_root_.BtcVerified.Script.ScriptNum.read_eq_some_iff _ _ _ _).mp h
  exact (_root_.BtcVerified.Script.ScriptNum.read_eq_some_iff _ _ _ _).mpr
    ⟨hl, fun h => absurd h (by decide), hd⟩

/-- A successful read, with or without the minimal-encoding requirement, is a
successful read without it, of the same value. -/
theorem read_false_of_read {m : Bool} {maxLength : Nat} {bytes : List UInt8} {n : Int}
    (h : _root_.BtcVerified.Script.ScriptNum.read m maxLength bytes = some n) :
    _root_.BtcVerified.Script.ScriptNum.read false maxLength bytes = some n := by
  cases m
  · exact h
  · exact read_false_of_read_true h

/-- On a minimal encoding, reading with and without the minimal-encoding
requirement gives the same result. -/
theorem read_true_eq_of_isMinimal {maxLength : Nat} {bytes : List UInt8}
    (h : _root_.BtcVerified.Script.ScriptNum.IsMinimal bytes = true) :
    _root_.BtcVerified.Script.ScriptNum.read true maxLength bytes =
      _root_.BtcVerified.Script.ScriptNum.read false maxLength bytes := by
  simp [_root_.BtcVerified.Script.ScriptNum.read, h]

/-- A value read from at most four bytes, with or without the minimal-encoding
requirement, is below `2 ^ 31` in magnitude. -/
theorem abs_lt_of_read_four {m : Bool} {x : List UInt8} {k : Int}
    (h : _root_.BtcVerified.Script.ScriptNum.read m 4 x = some k) : |k| < 2 ^ 31 :=
  _root_.BtcVerified.Script.ScriptNum.abs_lt_of_read_eq_some h

/-- Read a 4-byte numeric operand that must be minimally encoded, as
`MakeScriptNum(v, true, 4)` does. -/
def readNumberMinimal (bytes : List UInt8) : Except ScriptError Int :=
  match _root_.BtcVerified.Script.ScriptNum.read true 4 bytes with
  | some n => .ok n
  | none => .error .invalidNumber

/-- A successful minimal 4-byte read is a successful rule read of the same
value. -/
theorem readNumber_of_readNumberMinimal {x : List UInt8} {n : Int}
    (h : readNumberMinimal x = .ok n) : readNumber x = .ok n := by
  unfold readNumberMinimal at h
  unfold readNumber
  cases hr : _root_.BtcVerified.Script.ScriptNum.read true 4 x with
  | none => rw [hr] at h; cases h
  | some k =>
    rw [hr] at h
    cases h
    rw [read_false_of_read_true hr]

/-- On a minimal encoding, the minimal 4-byte read is the rule's read. -/
theorem readNumberMinimal_eq_of_isMinimal {x : List UInt8}
    (h : _root_.BtcVerified.Script.ScriptNum.IsMinimal x = true) :
    readNumberMinimal x = readNumber x := by
  unfold readNumberMinimal readNumber
  rw [read_true_eq_of_isMinimal h]
  rfl

/-- The stack function of a one-operand numeric opcode with the operand read
minimally. -/
def unaryStackMinimal (f : Int → Int) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | [] => .error .invalidStackOperation
  | x :: rest => match readNumberMinimal x with
    | .ok n => .ok (_root_.BtcVerified.Script.ScriptNum.encode (f n) :: rest)
    | .error e => .error e

/-- The stack function of a two-operand numeric opcode with the operands read
minimally. -/
def binaryStackMinimal (f : Int → Int → Int) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | x2 :: x1 :: rest => match readNumberMinimal x1, readNumberMinimal x2 with
    | .ok a, .ok b => .ok (_root_.BtcVerified.Script.ScriptNum.encode (f a b) :: rest)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error .invalidStackOperation

/-- The stack function `g` is stricter than `f`: whenever `g` succeeds, `f`
succeeds with the same stack. -/
def StackStricter (g f : List (List UInt8) → Except ScriptError (List (List UInt8))) : Prop :=
  ∀ st st', g st = .ok st' → f st = .ok st'

/-- Every stack function is stricter than itself. -/
theorem StackStricter.refl (f : List (List UInt8) → Except ScriptError (List (List UInt8))) :
    StackStricter f f := fun _ _ h => h

/-- The unary stack function with the minimal read is stricter than the
rule's. -/
theorem unaryStackMinimal_stricter (f : Int → Int) :
    StackStricter (unaryStackMinimal f) (unaryStack f) := by
  intro st st' h
  unfold unaryStackMinimal at h
  unfold unaryStack
  rcases st with _ | ⟨x, rest⟩
  · cases h
  · simp only at h ⊢
    cases hx : readNumberMinimal x with
    | error e => rw [hx] at h; cases h
    | ok n => rw [hx] at h; rw [readNumber_of_readNumberMinimal hx]; exact h

/-- The binary stack function with the minimal read is stricter than the
rule's. -/
theorem binaryStackMinimal_stricter (f : Int → Int → Int) :
    StackStricter (binaryStackMinimal f) (binaryStack f) := by
  intro st st' h
  unfold binaryStackMinimal at h
  unfold binaryStack
  rcases st with _ | ⟨x2, _ | ⟨x1, rest⟩⟩
  · cases h
  · cases h
  · simp only at h ⊢
    cases h1 : readNumberMinimal x1 with
    | error e => rw [h1] at h; cases h
    | ok a =>
      cases h2 : readNumberMinimal x2 with
      | error e => rw [h1, h2] at h; cases h
      | ok b =>
        rw [h1, h2] at h
        rw [readNumber_of_readNumberMinimal h1, readNumber_of_readNumberMinimal h2]
        exact h

/-- With a minimally encoded top item, the unary stack function with the
minimal read is the rule's. -/
theorem unaryStackMinimal_eq_of_isMinimal (f : Int → Int) (x : List UInt8)
    (rest : List (List UInt8)) (hx : _root_.BtcVerified.Script.ScriptNum.IsMinimal x = true) :
    unaryStackMinimal f (x :: rest) = unaryStack f (x :: rest) := by
  simp only [unaryStackMinimal, unaryStack, readNumberMinimal_eq_of_isMinimal hx]
  cases readNumber x <;> rfl

/-- With two minimally encoded top items, the binary stack function with the
minimal read is the rule's. -/
theorem binaryStackMinimal_eq_of_isMinimal (f : Int → Int → Int) (x2 x1 : List UInt8)
    (rest : List (List UInt8)) (h2 : _root_.BtcVerified.Script.ScriptNum.IsMinimal x2 = true)
    (h1 : _root_.BtcVerified.Script.ScriptNum.IsMinimal x1 = true) :
    binaryStackMinimal f (x2 :: x1 :: rest) = binaryStack f (x2 :: x1 :: rest) := by
  simp only [binaryStackMinimal, binaryStack, readNumberMinimal_eq_of_isMinimal h1,
    readNumberMinimal_eq_of_isMinimal h2]
  cases readNumber x1 <;> cases readNumber x2 <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- **Lifting with the minimal flag set.** A data-stack handler that, with
the data stack's minimal flag set, computes a stack function `g` stricter
than the stack function `f` the Lean `execute` lifts for each byte it serves
(none of them conditional), is accept-only for those bytes under the cover
`dstackMinimal = true`. -/
theorem refines_of_stackHandler_minimal {h : GoString}
    {g f : List (List UInt8) → Except ScriptError (List (List UInt8))} {handles : w8 → Prop}
    (hh : StackHandler (GF := GF) (· = true) h g) (hgf : StackStricter g f)
    (hcond : ∀ v, handles v → (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = false)
    (hexec : ∀ v, handles v → ∀ ctx data nextByte s,
      execute ctx data nextByte (Opcode.ofByte (UInt8.ofBitVec v)) s = liftStack f s) :
    HandlerRefinesStrict I X (fun F _ => F.mode.dstackMinimal = true) h handles := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (hcond value hv)
  rw [runOpcode_of_executing hexecuting, hexec value hv]
  have hsmall : s.stack.length < 2 ^ 30 := by have := hpre.small; omega
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  icases ownEngine_dstack I X vm F ctx s $$ Heng with ⟨Hd, %Hrel, Hclose⟩
  iapply (hh vm opp dataSl F.mode.dstackMinimal s.stack value name data hcov hsmall)
    $$ [$Hd $Hop $Hdata]
  inext
  iintro %err Hpost
  iapply HΦ
  unfold StackPost
  cases hg : g s.stack with
  | ok st =>
    have hf : f s.stack = .ok st := hgf _ _ hg
    unfold liftStack
    rw [hf]
    icases Hpost with ⟨%Herr, Hd⟩
    unfold HandlerPostStrict
    ileft
    isplitr
    · ipureintro; exact Herr
    · ispecialize Hclose $$ %st
      iapply Hclose
      iexact Hd
  | error e =>
    icases Hpost with ⟨%Herr, %st, Hd⟩
    have hclose : iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s') ⊢
        HandlerPostStrict I X vm F ctx (liftStack f s) err := by
      unfold liftStack
      cases f s.stack with
      | ok st' =>
        unfold HandlerPostStrict
        iintro H
        iright
        iexact H
      | error e' =>
        unfold HandlerPostStrict
        iintro H
        iexact H
    iapply hclose
    isplitr
    · ipureintro; exact Herr
    · iexists { s with stack := st.map toU8 }
      ispecialize Hclose $$ %(st.map toU8)
      iapply Hclose
      iExactEq Hd
      simp [ownDStack, List.map_map, Function.comp_def]

end

end TxscriptEngine
end Perennial
