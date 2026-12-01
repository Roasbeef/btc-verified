import BtcLean.Script.Interpreter.Operations

/-!
  # What a condition leaves on the stack

  Every LeanScript condition is compiled to a script fragment that consumes
  its own witness items from the top of the stack. A `.verify` fragment then
  leaves nothing (it aborts the script when the condition fails); a `.bool`
  fragment leaves exactly one Boolean element, `[0x01]` for true and the
  empty string for false, the encodings `OP_CHECKSIG`, `OP_EQUAL` and
  `OP_NUMEQUAL` push.

  Indexing conditions by `Out` makes composition type-safe: sequencing needs
  a `.verify` left part, so no stray Boolean is ever left under the next
  fragment, and a tapscript leaf must be a `.bool` condition, so it leaves
  the single element the clean-stack rule requires.
-/

namespace LeanScript

open BtcLean.Script

/-- The shape of what a compiled condition leaves on the stack. -/
inductive Out where
  /-- Nothing: the fragment aborts unless the condition holds. -/
  | verify
  /-- One Boolean element: `[0x01]` or the empty string. -/
  | bool
  deriving DecidableEq, Repr

/-- The elements a fragment of this shape leaves for a result `v`: none for
`.verify`, the Boolean encoding of `v` for `.bool`. -/
def Out.push : Out → Bool → List (List UInt8)
  | .verify, _ => []
  | .bool, v => [Interpreter.encodeBool v]

/-- A fragment leaves at most one element. -/
theorem Out.push_length_le (o : Out) (v : Bool) : (o.push v).length ≤ 1 := by
  cases o <;> simp [Out.push]

end LeanScript
