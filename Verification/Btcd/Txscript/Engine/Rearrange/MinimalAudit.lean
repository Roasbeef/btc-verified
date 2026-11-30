import Txscript.Engine.Rearrange.PickRollMinimal
import Lean

/-!
  # Axiom audit for `OP_PICK` and `OP_ROLL` with MINIMALDATA on

  Checks the transitive axiom dependencies of every theorem in
  `PickRollMinimal.lean` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. Go semantics (type assumptions,
  `FuncUnfold`) are hypotheses of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.pickRollStackMinimal_stricter,
      ``Perennial.TxscriptEngine.pickRollStackMinimal_eq_of_isMinimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodePick_minimal,
      ``Perennial.TxscriptEngine.stackHandler_opcodeRoll_minimal,
      ``Perennial.TxscriptEngine.refines_opcodePick_minimal,
      ``Perennial.TxscriptEngine.refines_opcodePick_strict,
      ``Perennial.TxscriptEngine.refines_opcodeRoll_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeRoll_strict] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
