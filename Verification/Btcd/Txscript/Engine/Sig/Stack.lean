import Txscript.Engine.Sig.Error
import Txscript.Engine.Sig.Env

/-!
  # The engine operations the signature opcodes call, over `ExecState`

  The fork's stack methods (`txscript/stack.go`) and the two small engine
  helpers the signature opcodes use, as functions on the Lean execution
  state, top of stack first, each returning `Except SigError`. The stack
  proofs (`Txscript/Stack/`) already give the Go methods these list
  equations; the models below call these functions in exactly the order the
  Go handlers call the methods.

  * `popByteArray`: `PopByteArray` (`nipN(0)`); fails on an empty stack.
  * `popInt minimal`: `PopInt`, which pops and then decodes with
    `MakeScriptNum(so, verifyMinimalData, 4)`, i.e. `ScriptNum.read minimal
    4`.
  * `popBool`: `PopBool` (`asBool`, the Lean `castToBool`).
  * `pushBool`, `pushInt`, `pushByteArray`: `PushBool` (`fromBool`, the
    Lean `encodeBool`), `PushInt` (`scriptNum.Bytes`, the Lean
    `ScriptNum.encode`), `PushByteArray`.
  * `popN n`: the handlers' `for i := 0; i < n; i++ { PopByteArray }` loops,
    first popped first.
  * `abstractVerify e`: `abstractVerify(op, vm, e)`.
  * `tallySigOp`: `taprootExecutionCtx.tallysigOp`, which subtracts 50 from
    `sigOpsBudget` and fails if the result is negative. The budget is an
    `int32` in Go and an `Int` here; it starts at `50 + witness size` and only
    falls, by 50 at a time and never below `-50`, so it stays in range.
  * `clampInt32`: `scriptNum.Int32`.

  `Agrees go rule` is the comparison every verdict theorem states: both
  fail, or both succeed with the same value (`Agrees.eq_ok`,
  `Agrees.eq_error`).

  Checked claims:
  * `castToBool_encodeBool`: popping a pushed Boolean returns it.
  * `abstractVerify_pushBool`: `abstractVerify` after `pushBool b` succeeds,
    leaving the state as it was, exactly when `b`.
  * `popN_eq`: `popN n` succeeds exactly when the stack has at least `n`
    items, returning the top `n` and the rest.
  * `clampInt32_of_abs_lt`: `scriptNum.Int32` is the identity on values below
    `2 ^ 31` in magnitude.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcVerified.Script (ExecState castToBool)
open _root_.BtcVerified.Script.Interpreter (encodeBool)

/-- The verdict comparison: both sides fail, or both succeed with the same
value. -/
def Agrees {ε ε' α : Type} : Except ε α → Except ε' α → Prop
  | .ok a, .ok b => a = b
  | .error _, .error _ => True
  | _, _ => False

/-- A computation that agrees with a success returns that success. -/
theorem Agrees.eq_ok {ε ε' α : Type} {x : Except ε α} {a : α} (h : Agrees x (.ok a : Except ε' α)) :
    x = .ok a := by
  cases x with
  | ok b => exact congrArg _ h
  | error _ => exact h.elim

/-- A computation that agrees with a failure fails. -/
theorem Agrees.eq_error {ε ε' α : Type} {x : Except ε α} {e' : ε'}
    (h : Agrees x (.error e' : Except ε' α)) : ∃ e, x = .error e := by
  cases x with
  | ok b => exact h.elim
  | error e => exact ⟨e, rfl⟩

/-- `stack.PopByteArray`: the top item and the rest, or an error on an empty
stack. -/
def popByteArray (s : ExecState) : Except SigError (List UInt8 × ExecState) :=
  match s.stack with
  | top :: rest => .ok (top, { s with stack := rest })
  | [] => .error .invalidStackOperation

/-- `stack.PopInt`: pop, then decode a script number of at most four bytes,
minimally encoded when `minimal`. -/
def popInt (minimal : Bool) (s : ExecState) : Except SigError (Int × ExecState) := do
  let (bytes, s) ← popByteArray s
  match _root_.BtcVerified.Script.ScriptNum.read minimal 4 bytes with
  | some n => .ok (n, s)
  | none => .error .invalidNumber

/-- `stack.PopBool`: pop and read the item as a Boolean. -/
def popBool (s : ExecState) : Except SigError (Bool × ExecState) := do
  let (bytes, s) ← popByteArray s
  .ok (castToBool bytes, s)

/-- `stack.PushByteArray`. -/
def pushByteArray (bytes : List UInt8) (s : ExecState) : ExecState :=
  { s with stack := bytes :: s.stack }

/-- `stack.PushBool`: push `[0x01]` or the empty item. -/
def pushBool (b : Bool) (s : ExecState) : ExecState := pushByteArray (encodeBool b) s

/-- `stack.PushInt`: push the minimal encoding of the number. -/
def pushInt (n : Int) (s : ExecState) : ExecState :=
  pushByteArray (_root_.BtcVerified.Script.ScriptNum.encode n) s

/-- The handlers' pop loops: pop `n` items, first popped first. -/
def popN : Nat → ExecState → Except SigError (List (List UInt8) × ExecState)
  | 0, s => .ok ([], s)
  | n + 1, s => do
    let (x, s) ← popByteArray s
    let (xs, s) ← popN n s
    .ok (x :: xs, s)

/-- `abstractVerify(op, vm, e)`: pop a Boolean and fail with `e` if it is
false. -/
def abstractVerify (e : SigError) (s : ExecState) : Except SigError ExecState := do
  let (b, s) ← popBool s
  if !b then .error e else .ok s

/-- `taprootExecutionCtx.tallysigOp`: spend 50 units of the budget, failing if
it goes negative. -/
def tallySigOp (s : ExecState) : Except SigError ExecState :=
  let w := s.validationWeight - 50
  if w < 0 then .error .taprootMaxSigOps else .ok { s with validationWeight := w }

/-- `scriptNum.Int32`: clamp to the `int32` range. -/
def clampInt32 (n : Int) : Int :=
  if n > 2147483647 then 2147483647 else if n < -2147483648 then -2147483648 else n

/-- Reading back a pushed Boolean gives the Boolean. -/
theorem castToBool_encodeBool (b : Bool) : castToBool (encodeBool b) = b := by
  cases b <;> rfl

/-- `abstractVerify` after pushing `b` returns the state before the push when
`b` holds, and fails otherwise. -/
theorem abstractVerify_pushBool (e : SigError) (b : Bool) (s : ExecState) :
    abstractVerify e (pushBool b s) = if b then .ok s else .error e := by
  cases b <;> rfl

/-- `popN n` succeeds exactly on a stack of at least `n` items, returning its
top `n` items and the state with them removed. -/
theorem popN_eq (n : Nat) (s : ExecState) :
    popN n s = if n ≤ s.stack.length then
      .ok (s.stack.take n, { s with stack := s.stack.drop n })
    else .error .invalidStackOperation := by
  induction n generalizing s with
  | zero => simp [popN]
  | succ n ih =>
    obtain ⟨stack, a, c, o, p, cs, w⟩ := s
    cases stack with
    | nil => simp [popN, popByteArray, bind, Except.bind]
    | cons x rest =>
      simp only [popN, popByteArray, bind, Except.bind, ih]
      by_cases h : n ≤ rest.length <;> simp [h]

/-- `scriptNum.Int32` leaves a value below `2 ^ 31` in magnitude unchanged. -/
theorem clampInt32_of_abs_lt {n : Int} (h : |n| < 2 ^ 31) : clampInt32 n = n := by
  rw [abs_lt] at h
  unfold clampInt32
  split_ifs <;> omega

end Sig
end TxscriptEngine
end Perennial
