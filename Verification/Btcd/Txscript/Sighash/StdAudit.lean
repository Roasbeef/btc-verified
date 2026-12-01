import Txscript.Sighash.StdBuffer
import Txscript.Sighash.Residual
import Lean

/-!
  # Axiom audit for the standard-library proofs of the sighash code

  Checks the transitive axiom dependencies of the theorems below against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`, plus
  the natively checked `bv_decide` certificates of the codec proofs
  (`AGENTS.md`). The `FuncUnfold` and `TypeAssumptions` instances and the
  remaining contracts are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptSighash.bytesPointsto_pos,
      ``Perennial.TxscriptSighash.arrayElems_bytes_bounds,
      ``Perennial.TxscriptSighash.typedPointsto_byte_array_bounds,
      ``Perennial.TxscriptSighash.ownSlice_bytes_len_le,
      ``Perennial.TxscriptSighash.ownSliceCap_bytes_le,
      ``Perennial.TxscriptSighash.ownSlice_bytes_cap_le,
      ``Perennial.TxscriptSighash.ownSlice_reslice,
      ``Perennial.TxscriptSighash.wpBufferLen,
      ``Perennial.TxscriptSighash.wpBufferTryGrowByReslice,
      ``Perennial.TxscriptSighash.wpGrowSlice,
      ``Perennial.TxscriptSighash.wpBufferGrow_of,
      ``Perennial.TxscriptSighash.wpBufferGrow,
      ``Perennial.TxscriptSighash.bufferBytesContract_proved,
      ``Perennial.TxscriptSighash.bufferWriteContract_of,
      ``Perennial.TxscriptSighash.bufferWriteByteContract_of,
      ``Perennial.TxscriptSighash.bufferWriteContract_proved,
      ``Perennial.TxscriptSighash.bufferWriteByteContract_proved,
      ``Perennial.TxscriptSighash.SighashContracts.ofStd,
      ``Perennial.TxscriptSighash.SighashResidual.contracts,
      ``Perennial.TxscriptSighash.SighashResidual.contracts_digest] do
    let axioms ← liftCoreM (collectAxioms name)
    -- The repository's codec laws (`BtcLean.CompactSize`) carry
    -- `bv_decide` certificates; they reach `SighashContracts.ofStd` through the
    -- `Codec` instances the contract statements mention and are on the
    -- repository allowlist.
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
