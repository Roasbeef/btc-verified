import Txscript.Engine.Sig.Go.StdCheckSignature
import Txscript.Engine.Sig.Go.StdErrorsAs
import Lean

/-!
  # Axiom audit for the standard-library proofs of the signature opcodes

  Checks the transitive axiom dependencies of the theorems below against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`
  (`AGENTS.md`). The `FuncUnfold` and `TypeAssumptions` instances and the
  remaining contracts (`SigCacheMethodContract`) are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.wpCheckSignature_nil,
      ``Perennial.TxscriptEngine.Sig.wpCheckSignature_of_cache,
      ``Perennial.TxscriptEngine.Sig.typeSetContains_method,
      ``Perennial.TxscriptEngine.Sig.asTypeTyped_of_not_assignable,
      ``Perennial.TxscriptEngine.Sig.wpAsAssign,
      ``Perennial.TxscriptEngine.Sig.wpAsWalk_match,
      ``Perennial.TxscriptEngine.Sig.wpAsWalk_leaf,
      ``Perennial.TxscriptEngine.Sig.wpAs_match,
      ``Perennial.TxscriptEngine.Sig.wpAs_leaf,
      ``Perennial.TxscriptEngine.Sig.identByName_error_ty,
      ``Perennial.TxscriptEngine.Sig.errorString_ne_error_ty,
      ``Perennial.TxscriptEngine.Sig.underlying_error_ty,
      ``Perennial.TxscriptEngine.Sig.isInterfaceType_error_ty,
      ``Perennial.TxscriptEngine.Sig.asTarget_error_ty,
      ``Perennial.TxscriptEngine.Sig.isLeafError_errorString,
      ``Perennial.TxscriptEngine.Sig.asAssignable_errorString,
      ``Perennial.TxscriptEngine.Sig.asDecided_errorString,
      ``Perennial.TxscriptEngine.Sig.wpErrorsAsScript,
      ``Perennial.TxscriptEngine.Sig.wpErrorsAsErrorString,
      ``Perennial.TxscriptEngine.Sig.wpErrorsAsEcdsa] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
