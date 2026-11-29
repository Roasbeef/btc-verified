import BtcVerified.Script.Num
import BtcVerified.Script.Interpreter.Opcode
import BtcVerified.Script.Interpreter.ScriptError
import BtcVerified.Script.Interpreter.ExecState

/-!
  # Stack, numeric and comparison operations

  The building blocks the opcode dispatch is written with. Each takes the
  execution state and either fails with the error Bitcoin Core raises or
  returns the new state (`src/script/interpreter.cpp:652-1045`, v28.0).

  * Numeric operands are read with `ScriptNum.read false 4`: at most four
    bytes, any encoding (MINIMALDATA is policy). A longer operand fails with
    `invalidNumber`, Core's `scriptnum_error`. Results are pushed with
    `ScriptNum.encode` and may be five bytes long.
  * Booleans are pushed as `[0x01]` for true and `[]` for false, the bytes of
    Core's `vchTrue`/`vchFalse` and of `CScriptNum(1)`/`CScriptNum(0)`.

  Checked claims:
  * `shuffle_mem`: the pure stack rearrangements only rearrange and copy
    elements of the input stack.
-/

namespace BtcVerified.Script

namespace Interpreter

/-- A boolean as a stack element: `[0x01]` for true, the empty string for false. -/
def encodeBool (b : Bool) : List UInt8 := if b then [1] else []

/-- A proposition's truth value as a Script number: `1` or `0`. -/
def boolNumber (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- Read a 4-byte numeric operand, as `CScriptNum(vch, false)` does. -/
def readNumber (bytes : List UInt8) : Except ScriptError Int :=
  match ScriptNum.read false 4 bytes with
  | some n => .ok n
  | none => .error .invalidNumber

/-- The pure stack rearrangements: the result of the opcode on the stack, or
`none` when the stack is too short (`interpreter.cpp:694-869`). The head of
each list is the stack top, so Core's `(x1 x2 -- x2 x1)` is
`a :: b :: r ↦ b :: a :: r` with `a = x2`. -/
def shuffle : Opcode → List (List UInt8) → Option (List (List UInt8))
  | .twoDrop, _ :: _ :: r => some r
  | .twoDup, a :: b :: r => some (a :: b :: a :: b :: r)
  | .threeDup, a :: b :: c :: r => some (a :: b :: c :: a :: b :: c :: r)
  | .twoOver, a :: b :: c :: d :: r => some (c :: d :: a :: b :: c :: d :: r)
  | .twoRot, a :: b :: c :: d :: e :: f :: r => some (e :: f :: a :: b :: c :: d :: r)
  | .twoSwap, a :: b :: c :: d :: r => some (c :: d :: a :: b :: r)
  | .ifDup, a :: r => some (if castToBool a then a :: a :: r else a :: r)
  | .drop, _ :: r => some r
  | .dup, a :: r => some (a :: a :: r)
  | .nip, a :: _ :: r => some (a :: r)
  | .over, a :: b :: r => some (b :: a :: b :: r)
  | .rot, a :: b :: c :: r => some (c :: a :: b :: r)
  | .swap, a :: b :: r => some (b :: a :: r)
  | .tuck, a :: b :: r => some (a :: b :: a :: r)
  | _, _ => none

/-- Every element of a rearranged stack is an element of the original
stack. -/
theorem shuffle_mem {op : Opcode} {stack result : List (List UInt8)}
    (h : shuffle op stack = some result) : ∀ x ∈ result, x ∈ stack := by
  intro x hx
  unfold shuffle at h
  split at h <;> (try cases h) <;> (try split at hx) <;> simp_all <;> tauto

/-- Apply a stack rearrangement, failing on a short stack. -/
def applyShuffle (op : Opcode) (s : ExecState) : Except ScriptError ExecState :=
  match shuffle op s.stack with
  | some stack => .ok { s with stack }
  | none => .error .invalidStackOperation

/-- Push one element. -/
def push (item : List UInt8) (s : ExecState) : ExecState := { s with stack := item :: s.stack }

/-- `OP_VERIFY` and the `…VERIFY` tails: pop a true top element, or fail with
the given error on a false one (`interpreter.cpp:652-664`). -/
def verifyTop (err : ScriptError) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | [] => .error .invalidStackOperation
  | top :: rest => if castToBool top then .ok { s with stack := rest } else .error err

/-- A one-operand numeric opcode: replace the top number with `f` of it
(`interpreter.cpp:918-942`). -/
def unary (f : Int → Int) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | [] => .error .invalidStackOperation
  | x :: rest => do
    let n ← readNumber x
    .ok { s with stack := ScriptNum.encode (f n) :: rest }

/-- A two-operand numeric opcode `(x1 x2 -- f x1 x2)`, where `x2` is the top
(`interpreter.cpp:944-999`). -/
def binary (f : Int → Int → Int) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | x2 :: x1 :: rest => do
    let a ← readNumber x1
    let b ← readNumber x2
    .ok { s with stack := ScriptNum.encode (f a b) :: rest }
  | _ => .error .invalidStackOperation

/-- `OP_WITHIN (x min max -- min ≤ x < max)` (`interpreter.cpp:1001-1015`). -/
def within (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | high :: low :: x :: rest => do
    let x ← readNumber x
    let low ← readNumber low
    let high ← readNumber high
    .ok { s with stack := encodeBool (decide (low ≤ x ∧ x < high)) :: rest }
  | _ => .error .invalidStackOperation

/-- `OP_PICK` (`roll = false`) and `OP_ROLL` (`roll = true`): copy, or move,
the element `n` below the operand `n` to the top (`interpreter.cpp:822-838`). -/
def pickOrRoll (roll : Bool) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | x :: y :: rest => do
    let n ← readNumber x
    let below := y :: rest
    if n < 0 then .error .invalidStackOperation else
    match below[n.toNat]? with
    | none => .error .invalidStackOperation
    | some item =>
      .ok { s with stack := item :: (if roll then below.eraseIdx n.toNat else below) }
  | _ => .error .invalidStackOperation

/-- `OP_EQUAL` and `OP_EQUALVERIFY`: compare the top two elements byte for
byte (`interpreter.cpp:886-912`). -/
def equal (verify : Bool) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | b :: a :: rest =>
    if verify then
      if a = b then .ok { s with stack := rest } else .error .equalVerify
    else .ok { s with stack := encodeBool (decide (a = b)) :: rest }
  | _ => .error .invalidStackOperation

/-- Replace the top element with its hash (`interpreter.cpp:1021-1045`). -/
def hashTop (hash : List UInt8 → List UInt8) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | [] => .error .invalidStackOperation
  | x :: rest => .ok { s with stack := hash x :: rest }

end Interpreter

end BtcVerified.Script
