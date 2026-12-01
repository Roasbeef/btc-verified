/-!
  # The transitions of layertree's tree coin, as modelled

  The labels of the combined depth-`d` machine (`LayertreeD.lean`): an
  `EXIT_1` exit and a `JOIN_0` join.
-/

namespace LeanScript.Layertree

/-- A transition label of the combined machine. -/
inductive LayerOp where
  /-- `EXIT_1`: a leaf exits to its exit key. -/
  | exit : LayerOp
  /-- `JOIN_0`: the operator joins an opaque node at an empty position. -/
  | join : LayerOp

end LeanScript.Layertree
