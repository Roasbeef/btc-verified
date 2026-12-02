/-!
  # How Bitcoin Core treats an opcode byte

  The five outcomes a byte can have when `EvalScript` meets it
  (`interpreter.cpp:438-1223`, v28.0). `CoreOpcodeCheck` computes the class
  from Core's own tables and from the interpreter's opcode meaning, and proves
  the two agree on every byte.
-/

namespace BtcLean.Script.Interpreter

/-- The class of an opcode byte under one signature version. -/
inductive CoreOpcodeClass where
  /-- `OP_0`, the direct pushes and `OP_PUSHDATA1/2/4`: the `0 <= opcode <=
  OP_PUSHDATA4` push branch, outside the switch. -/
  | push
  /-- A byte with a `case` label in the `EvalScript` switch. -/
  | caseLabel
  /-- A byte of the `DISABLED_OPCODE` test: fails even in an unexecuted
  branch. -/
  | disabled
  /-- A byte of `IsOpSuccess` in tapscript: the pre-scan succeeds the whole
  script before it runs. -/
  | opSuccess
  /-- A byte with no `case` label, reaching `default:` (`BAD_OPCODE`). -/
  | badOpcode
  deriving DecidableEq, Repr

end BtcLean.Script.Interpreter
