import Lean
import BtcLean
import LeanScript
import ModuleAudit
/-!
  # The module-discipline audit executable

  `lake exe module-audit` imports the built library at runtime (the same
  posture as batteries' `runLinter`) and applies the policy in
  `ModuleAudit.lean`. Violations print with their module and the executable
  exits nonzero, failing CI alongside `lake build`/`lake test`/`lake lint`.

  It audits every library in `ModuleAudit.productionPolicies` (`BtcLean`
  and `LeanScript`). The static imports make the built libraries a
  compile-time prerequisite of this executable, so `lake exe module-audit`
  rebuilds stale `.olean`s before loading them into a runtime environment. The checker in
  `ModuleAudit` is independent of the audited library.
-/

open Lean Meta

/-- Import the built library and audit it. -/
unsafe def main (_ : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules
    (ModuleAudit.productionPolicies.map fun p => { module := p.libraryPrefix }).toArray {}
    (trustLevel := 1024) (loadExts := true)
  let mut code : UInt32 := 0
  for policy in ModuleAudit.productionPolicies do
    let (c, _) ← (ModuleAudit.run policy env).toIO
      { fileName := "<module-audit>", fileMap := default } { env }
    if c != 0 then code := c
  return code
