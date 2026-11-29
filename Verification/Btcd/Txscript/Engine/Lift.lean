import Txscript.Engine.Handler

/-!
  # Lifting data-stack handlers to the template

  Most opcode handlers read and write only the data stack: the
  rearrangements (`OP_DUP`, `OP_DROP`, …), the numeric opcodes, `OP_EQUAL`,
  the hashes, `OP_SIZE`. For them the Lean `execute` is a function of the
  stack alone, `liftStack f s` (`f` returns the new stack or an error), and
  the Go handler touches nothing but `vm.dstack`. `StackHandler cover h f`
  is the handler's triple over the data stack alone, and
  `refines_of_stackHandler` turns it into the full `HandlerRefines`: it
  opens `ownEngine` at the data stack, runs the triple, and closes the
  engine again. A worker proving such a handler states and proves only the
  `StackHandler` triple and a `liftStack` equation for `execute`.

  The triple is for an arbitrary `verifyMinimalData` flag satisfying
  `cover` (numeric handlers need it off: `PopInt` decodes under MINIMALDATA
  when it is on, which the Lean rule's `readNumber` does not), and for
  stacks below `2 ^ 30` items.

  Checked claims:
  * `refines_of_stackHandler`: a `StackHandler` triple and a `liftStack`
    equation for every byte the handler serves give `HandlerRefines` with
    the cover "the data stack's minimal flag satisfies `cover`".
  * `applyShuffle_eq_liftStack`, `unary_eq_liftStack`,
    `binary_eq_liftStack`, `hashTop_eq_liftStack`, `equal_eq_liftStack`:
    the Lean stack operations are `liftStack` of a stack function.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute applyShuffle shuffle unary binary hashTop
  equal readNumber)

namespace TxscriptEngine

/-- A Lean step that only replaces the stack: `f` of the stack, or its
error. -/
def liftStack (f : List (List UInt8) → Except ScriptError (List (List UInt8)))
    (s : ExecState) : Except ScriptError ExecState :=
  match f s.stack with
  | .ok st => .ok { s with stack := st }
  | .error e => .error e

/-- The stack function of a rearrangement. -/
def shuffleStack (op : Opcode) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match shuffle op st with
  | some st' => .ok st'
  | none => .error .invalidStackOperation

/-- A rearrangement is `liftStack` of its stack function. -/
theorem applyShuffle_eq_liftStack (op : Opcode) (s : ExecState) :
    applyShuffle op s = liftStack (shuffleStack op) s := by
  unfold applyShuffle liftStack shuffleStack
  cases shuffle op s.stack <;> rfl

/-- The stack function of a one-operand numeric opcode. -/
def unaryStack (f : Int → Int) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | [] => .error .invalidStackOperation
  | x :: rest => match readNumber x with
    | .ok n => .ok (_root_.BtcVerified.Script.ScriptNum.encode (f n) :: rest)
    | .error e => .error e

/-- A one-operand numeric opcode is `liftStack` of its stack function. -/
theorem unary_eq_liftStack (f : Int → Int) (s : ExecState) :
    unary f s = liftStack (unaryStack f) s := by
  unfold unary liftStack unaryStack
  rcases s.stack with _ | ⟨x, rest⟩
  · rfl
  · simp only; cases readNumber x <;> rfl

/-- The stack function of a two-operand numeric opcode. -/
def binaryStack (f : Int → Int → Int) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | x2 :: x1 :: rest => match readNumber x1, readNumber x2 with
    | .ok a, .ok b => .ok (_root_.BtcVerified.Script.ScriptNum.encode (f a b) :: rest)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error .invalidStackOperation

/-- A two-operand numeric opcode is `liftStack` of its stack function. -/
theorem binary_eq_liftStack (f : Int → Int → Int) (s : ExecState) :
    binary f s = liftStack (binaryStack f) s := by
  unfold binary liftStack binaryStack
  rcases s.stack with _ | ⟨x2, _ | ⟨x1, rest⟩⟩
  · rfl
  · rfl
  · simp only; cases readNumber x1 <;> cases readNumber x2 <;> rfl

/-- The stack function of a hash opcode. -/
def hashStack (hash : List UInt8 → List UInt8) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | [] => .error .invalidStackOperation
  | x :: rest => .ok (hash x :: rest)

/-- A hash opcode is `liftStack` of its stack function. -/
theorem hashTop_eq_liftStack (hash : List UInt8 → List UInt8) (s : ExecState) :
    hashTop hash s = liftStack (hashStack hash) s := by
  unfold hashTop liftStack hashStack
  rcases s.stack with _ | ⟨x, rest⟩ <;> rfl

/-- The stack function of `OP_EQUAL`/`OP_EQUALVERIFY`. -/
def equalStack (verify : Bool) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | b :: a :: rest =>
    if verify then (if a = b then .ok rest else .error .equalVerify)
    else .ok (_root_.BtcVerified.Script.Interpreter.encodeBool (decide (a = b)) :: rest)
  | _ => .error .invalidStackOperation

/-- `OP_EQUAL`/`OP_EQUALVERIFY` is `liftStack` of its stack function. -/
theorem equal_eq_liftStack (verify : Bool) (s : ExecState) :
    equal verify s = liftStack (equalStack verify) s := by
  unfold equal liftStack equalStack
  rcases s.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩
  · rfl
  · rfl
  · simp only; split_ifs <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- What a data-stack handler leaves: on success the nil error and the new
stack, on failure a non-nil error and some stack. -/
noncomputable def StackPost (vm : Loc) (minimal : Bool)
    (r : Except ScriptError (List (List UInt8))) (err : GoInterface) : IProp GF :=
  match r with
  | .ok st => iprop(⌜err = interface.nil⌝ ∗ ownStack (dstackRef vm) minimal (st.map ofU8))
  | .error _ => iprop(⌜err ≠ interface.nil⌝ ∗ ∃ st, ownStack (dstackRef vm) minimal st)

/-- **The data-stack handler triple.** Called on any opcode struct and data
slice, with only the engine's data stack owned (holding `st`, with a
minimal flag satisfying `cover`), the handler `h` computes the stack
function `f`. -/
def StackHandler (cover : Bool → Prop) (h : GoString)
    (f : List (List UInt8) → Except ScriptError (List (List UInt8))) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (minimal : Bool) (st : List (List UInt8)) (value : w8)
    (name : GoString) (data : List w8),
    cover minimal → st.length < 2 ^ 30 →
    {{ (ownStack (dstackRef vm) minimal (st.map ofU8) ∗ ownOpcode opp value name ∗
        dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; StackPost vm minimal (f st) err }}

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- **Lifting.** A data-stack handler whose stack function is what the Lean
`execute` does for each byte it serves (none of them conditional) refines
those bytes, under the cover "the data stack's minimal flag satisfies
`cover`". -/
theorem refines_of_stackHandler {cover : Bool → Prop} {h : GoString}
    {f : List (List UInt8) → Except ScriptError (List (List UInt8))} {handles : w8 → Prop}
    (hh : StackHandler (GF := GF) cover h f)
    (hcond : ∀ v, handles v → (Opcode.ofByte (UInt8.ofBitVec v)).isConditional = false)
    (hexec : ∀ v, handles v → ∀ ctx data nextByte s,
      execute ctx data nextByte (Opcode.ofByte (UInt8.ofBitVec v)) s = liftStack f s) :
    HandlerRefines I X (fun F _ => cover F.mode.dstackMinimal) h handles := by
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
  unfold liftStack
  unfold StackPost
  cases f s.stack with
  | ok st =>
    icases Hpost with ⟨%Herr, Hd⟩
    rw [handlerPost_ok]
    isplitr
    · ipureintro; exact Herr
    · ispecialize Hclose $$ %st
      iapply Hclose
      iexact Hd
  | error e =>
    icases Hpost with ⟨%Herr, %st, Hd⟩
    rw [handlerPost_error]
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
