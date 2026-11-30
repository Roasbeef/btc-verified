import Txscript.Engine.Sig.Stack

/-!
  # The accept-only verdict comparison

  `Agrees x y` (`Stack.lean`) says the Go-order model `x` and the rule `y`
  both fail or both succeed with the same value. With MINIMALDATA on, the
  model's `popInt true` rejects operands the rule reads, so the model is
  compared with the weaker `AgreesStrict x y`: a model success is a rule
  success with the same value, and a rule failure is a model failure.

  Checked claims:
  * `Agrees.strict`: `Agrees` implies `AgreesStrict`.
  * `AgreesStrict.eq_ok`, `AgreesStrict.eq_error`: a model success gives the
    rule's success; a rule failure gives a model failure.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

/-- The accept-only verdict comparison: a success of the first side is a
success of the second with the same value; a failure of the first side
agrees with anything. -/
def AgreesStrict {ε ε' α : Type} : Except ε α → Except ε' α → Prop
  | .ok a, .ok b => a = b
  | .ok _, .error _ => False
  | .error _, _ => True

/-- Agreement implies accept-only agreement. -/
theorem Agrees.strict {ε ε' α : Type} {x : Except ε α} {y : Except ε' α} (h : Agrees x y) :
    AgreesStrict x y := by
  cases x <;> cases y <;> first | exact h | exact h.elim

/-- When the first side succeeds, the second succeeds with the same value. -/
theorem AgreesStrict.eq_ok {ε ε' α : Type} {x : Except ε α} {y : Except ε' α} {a : α}
    (h : AgreesStrict x y) (hx : x = .ok a) : y = .ok a := by
  subst hx
  cases y with
  | ok b => exact congrArg _ h.symm
  | error _ => exact h.elim

/-- When the second side fails, so does the first. -/
theorem AgreesStrict.eq_error {ε ε' α : Type} {x : Except ε α} {e' : ε'}
    (h : AgreesStrict x (.error e' : Except ε' α)) : ∃ e, x = .error e := by
  cases x with
  | ok b => exact h.elim
  | error e => exact ⟨e, rfl⟩

end Sig
end TxscriptEngine
end Perennial
