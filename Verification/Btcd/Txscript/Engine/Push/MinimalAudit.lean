import Txscript.Engine.Push.CltvMinimal
import Txscript.Engine.Push.CsvMinimal
import Lean

/-!
  # Axiom audit for the lock-time handlers with MINIMALDATA on

  Checks the transitive axiom dependencies of every theorem in
  `CltvMinimal.lean` and `CsvMinimal.lean` against the repository's
  allowlist: `propext`, `Classical.choice`, `Quot.sound`. Go semantics
  (type assumptions, `FuncUnfold`) and the lock-time threshold value are
  hypotheses of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.refines_opcodeCheckLockTimeVerify_strict,
      ``Perennial.TxscriptEngine.refines_opcodeCheckLockTimeVerify_minimal,
      ``Perennial.TxscriptEngine.refines_opcodeCheckSequenceVerify_strict,
      ``Perennial.TxscriptEngine.refines_opcodeCheckSequenceVerify_minimal] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
