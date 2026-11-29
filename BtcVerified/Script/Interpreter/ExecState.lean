import BtcVerified.Script.CodeSeparator

/-!
  # The interpreter's execution state

  Everything `EvalScript` mutates while it walks a script
  (`src/script/interpreter.cpp:419-434`, v28.0): the main stack and the
  altstack, the condition stack of open `OP_IF` branches, the non-push
  opcode count, the opcode position, the last executed `OP_CODESEPARATOR`,
  and the tapscript signature-operation budget.

  Stacks are lists whose head is the top element. Core stores them as
  vectors whose back is the top; a caller converting a witness stack (bottom
  first) reverses it. The condition stack is a list of booleans, innermost
  branch first; the script executes exactly when every entry is true. Core's
  `ConditionStack` (`interpreter.cpp:256-318`) is an optimized encoding of
  the same list that only tracks the first false entry.
-/

namespace BtcVerified.Script

/-- The mutable state of one script execution. -/
structure ExecState where
  /-- The main stack, top element first. -/
  stack : List (List UInt8)
  /-- The altstack, top element first. -/
  altStack : List (List UInt8)
  /-- One entry per open conditional, innermost first: whether that branch
  executes. -/
  conditions : List Bool
  /-- Non-push opcodes seen so far, plus the keys of each executed
  `OP_CHECKMULTISIG` (legacy and witness v0 only). -/
  opCount : Nat
  /-- Zero-based index of the next opcode (`opcode_pos`). -/
  opcodePosition : Nat
  /-- The last executed `OP_CODESEPARATOR`, if any. -/
  codeSeparator : Option CodeSeparator
  /-- Remaining tapscript validation weight (`m_validation_weight_left`);
  unused outside tapscript. -/
  validationWeight : Int

/-- The state at the start of a script: the given stack, an empty altstack
and condition stack, no opcodes counted, no code separator executed. -/
def ExecState.initial (stack : List (List UInt8)) (validationWeight : Int) : ExecState :=
  ⟨stack, [], [], 0, 0, none, validationWeight⟩

end BtcVerified.Script
