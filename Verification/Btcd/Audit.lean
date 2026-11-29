import Proof
import Lean

/-!
  # Axiom audit for the Goose proof

  Check the transitive dependencies of the public clock and finality theorems
  on Perennial's Lean version. Each theorem's semantic hypotheses remain
  visible in its type.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.time.Time.unixSeconds_eq_words, ``Perennial.time.wpUnix_zero, ``Perennial.time.Time.wp_ptr_Unix_exact,
      ``Perennial.wpIsFinalizedTransaction] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
