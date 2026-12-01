import Mathlib.Tactic.Attr.Register

/-!
  # The rewriting set of the abstract interpreter

  `arun_simps` collects the facts that evaluate the abstract interpreter
  (`LeanScript/Abs/AStep.lean`) on a concrete leaf script: the meaning of
  each opcode byte under layertree's table and the definitions of the
  abstract steps.
-/

/-- Facts that evaluate the abstract interpreter on concrete scripts. -/
register_simp_attr arun_simps
