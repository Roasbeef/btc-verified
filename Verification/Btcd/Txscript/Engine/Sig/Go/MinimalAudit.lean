import Txscript.Engine.Sig.Go.SigHandlerMinimal
import Txscript.Engine.Sig.Go.CheckSigAddCoverMinimal
import Txscript.Engine.Sig.Go.CheckSigAddTapscriptMinimal
import Txscript.Engine.Sig.Go.CheckSigAddRefinesMinimal
import Txscript.Engine.Sig.Go.LegacySigCoverMinimal
import Txscript.Engine.Sig.Go.WitnessV0SigCoverMinimal
import Txscript.Engine.Sig.Go.MultiSigLegacyMinimal
import Txscript.Engine.Sig.Go.MultiSigWitnessV0Minimal
import Txscript.Engine.Sig.Go.MultiSigRefinesMinimal
import Txscript.Engine.Sig.Go.MultiSigWitnessV0RefinesMinimal
import Txscript.Engine.Sig.Go.RefinesCheckSigLegacyMinimal
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0Minimal
import Txscript.Engine.Sig.Go.TapscriptRefinesMinimal
import Txscript.Engine.Sig.Go.TapscriptAny
import Lean

/-!
  # Axiom audit for the signature handlers with MINIMALDATA free

  Checks the transitive axiom dependencies of every theorem in the
  `…Minimal` modules and `TapscriptAny.lean` of this directory against the
  repository's allowlist:
  `propext`, `Classical.choice`, `Quot.sound`, plus the natively checked
  LRAT certificates `bv_decide` records, as `Audit.lean` here allows. The
  crypto, sighash and dependency contracts are hypotheses of each theorem,
  never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptEngine.Sig.SigHandlerRefines.strict,
      ``Perennial.TxscriptEngine.Sig.HandlerRefinesStrict.toSig,
      ``Perennial.TxscriptEngine.Sig.CheckSigAddCover.toMinimal,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigAdd_minimal,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckSigAdd_minimal_any,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigAdd_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigAdd_strict,
      ``Perennial.TxscriptEngine.Sig.LegacySigCover.toMinimal,
      ``Perennial.TxscriptEngine.Sig.WitnessV0SigCover.toMinimal,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckMultiSigLegacy_minimal,
      ``Perennial.TxscriptEngine.Sig.wpOpcodeCheckMultiSigWitnessV0_minimal,
      ``Perennial.TxscriptEngine.Sig.tapRestricts_tapOpsAny,
      ``Perennial.TxscriptEngine.Sig.tapModelPost_of_restrict,
      ``Perennial.TxscriptEngine.Sig.ownHashCache_sigHashesV1,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSig_legacy_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSigVerify_legacy_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSig_witnessV0_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckMultiSigVerify_witnessV0_minimal,
      ``Perennial.TxscriptEngine.Sig.TapSigCover.toMinimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_legacy_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_legacy_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_witnessV0_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_witnessV0_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSig_tapscript_minimal,
      ``Perennial.TxscriptEngine.Sig.refines_opcodeCheckSigVerify_tapscript_minimal] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
