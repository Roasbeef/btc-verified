import BtcLean.Script.Interpreter.Operations

/-!
  # Numeric operations under MINIMALDATA

  Bitcoin Core reads every numeric operand with
  `CScriptNum(vch, fRequireMinimal)`, where `fRequireMinimal` is the
  MINIMALDATA flag (`src/script/interpreter.cpp:431`, v28.0, and the reads
  at `:829, 928, 961-962, 1006-1008`). Under MINIMALDATA a non-minimally
  encoded operand throws `scriptnum_error`, which `EvalScript` reports as
  `SCRIPT_ERR_UNKNOWN_ERROR` (`:1225-1228`), the same as an overlong operand:
  here both are `invalidNumber`. Each operation takes `requireMinimal`; with
  it `false` it is the consensus operation of `Operations` by definition.

  Checked claims:
  * `readNumberWith_false`, `unaryWith_false`, `binaryWith_false`,
    `withinWith_false`, `pickOrRollWith_false`: without MINIMALDATA each
    operation is the consensus one.
  * `readNumberWith_of_true`: a read that succeeds requiring minimality
    succeeds, with the same value, without it.
-/

namespace BtcLean.Script

namespace Interpreter

/-- Read a 4-byte numeric operand, as `CScriptNum(vch, requireMinimal)` does. -/
def readNumberWith (requireMinimal : Bool) (bytes : List UInt8) : Except ScriptError Int :=
  match ScriptNum.read requireMinimal 4 bytes with
  | some n => .ok n
  | none => .error .invalidNumber

/-- Without MINIMALDATA, reading an operand is the consensus read. -/
theorem readNumberWith_false (bytes : List UInt8) : readNumberWith false bytes = readNumber bytes :=
  rfl

/-- A read that succeeds requiring minimality succeeds with the same value
without it. -/
theorem readNumberWith_of_true {bytes : List UInt8} {n : Int}
    (h : readNumberWith true bytes = .ok n) : readNumberWith false bytes = .ok n := by
  unfold readNumberWith at h ⊢
  split at h
  · rename_i m hm
    cases h
    obtain ⟨hl, -, hd⟩ := (ScriptNum.read_eq_some_iff _ _ _ _).mp hm
    rw [(ScriptNum.read_eq_some_iff false 4 bytes n).mpr ⟨hl, by simp, hd⟩]
  · cases h

/-- A one-operand numeric opcode (`interpreter.cpp:918-942`). -/
def unaryWith (requireMinimal : Bool) (f : Int → Int) (s : ExecState) :
    Except ScriptError ExecState :=
  match s.stack with
  | [] => .error .invalidStackOperation
  | x :: rest => do
    let n ← readNumberWith requireMinimal x
    .ok { s with stack := ScriptNum.encode (f n) :: rest }

/-- Without MINIMALDATA a one-operand numeric opcode is the consensus one. -/
theorem unaryWith_false (f : Int → Int) (s : ExecState) : unaryWith false f s = unary f s := rfl

/-- A two-operand numeric opcode `(x1 x2 -- f x1 x2)`, `x1` read first
(`interpreter.cpp:944-999`). -/
def binaryWith (requireMinimal : Bool) (f : Int → Int → Int) (s : ExecState) :
    Except ScriptError ExecState :=
  match s.stack with
  | x2 :: x1 :: rest => do
    let a ← readNumberWith requireMinimal x1
    let b ← readNumberWith requireMinimal x2
    .ok { s with stack := ScriptNum.encode (f a b) :: rest }
  | _ => .error .invalidStackOperation

/-- Without MINIMALDATA a two-operand numeric opcode is the consensus one. -/
theorem binaryWith_false (f : Int → Int → Int) (s : ExecState) :
    binaryWith false f s = binary f s := rfl

/-- `OP_WITHIN (x min max -- min ≤ x < max)` (`interpreter.cpp:1001-1015`). -/
def withinWith (requireMinimal : Bool) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | high :: low :: x :: rest => do
    let x ← readNumberWith requireMinimal x
    let low ← readNumberWith requireMinimal low
    let high ← readNumberWith requireMinimal high
    .ok { s with stack := encodeBool (decide (low ≤ x ∧ x < high)) :: rest }
  | _ => .error .invalidStackOperation

/-- Without MINIMALDATA `OP_WITHIN` is the consensus one. -/
theorem withinWith_false (s : ExecState) : withinWith false s = within s := rfl

/-- `OP_PICK` and `OP_ROLL` (`interpreter.cpp:822-838`). -/
def pickOrRollWith (requireMinimal roll : Bool) (s : ExecState) :
    Except ScriptError ExecState :=
  match s.stack with
  | x :: y :: rest => do
    let n ← readNumberWith requireMinimal x
    let below := y :: rest
    if n < 0 then .error .invalidStackOperation else
    match below[n.toNat]? with
    | none => .error .invalidStackOperation
    | some item =>
      .ok { s with stack := item :: (if roll then below.eraseIdx n.toNat else below) }
  | _ => .error .invalidStackOperation

/-- Without MINIMALDATA `OP_PICK` and `OP_ROLL` are the consensus ones. -/
theorem pickOrRollWith_false (roll : Bool) (s : ExecState) :
    pickOrRollWith false roll s = pickOrRoll roll s := rfl

end Interpreter

end BtcLean.Script
