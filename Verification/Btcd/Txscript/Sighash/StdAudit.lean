import Txscript.Sighash.StdBuffer
import Txscript.Sighash.Residual
import Txscript.Sighash.StdWire
import Txscript.Sighash.StdBinaryWrite
import Txscript.Sighash.StdSerialize
import Txscript.Sighash.StdDoubleHashRaw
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
      ``Perennial.TxscriptSighash.SighashResidual.contracts_digest,
      ``Perennial.TxscriptSighash.doubleHashRawContract_of,
      ``Perennial.TxscriptSighash.wpPutUint32Val,
      ``Perennial.TxscriptSighash.wpPutUint64Val,
      ``Perennial.TxscriptSighash.wpIntDataSize_uint32,
      ``Perennial.TxscriptSighash.wpIntDataSize_int32,
      ``Perennial.TxscriptSighash.wpIntDataSize_int64,
      ``Perennial.TxscriptSighash.wpEncodeFast_uint32,
      ``Perennial.TxscriptSighash.wpEncodeFast_int32,
      ``Perennial.TxscriptSighash.wpEncodeFast_int64,
      ``Perennial.TxscriptSighash.wpBinaryWrite_of,
      ``Perennial.TxscriptSighash.binaryWriteContract_proved,
      ``Perennial.TxscriptSighash.list_set_self,
      ``Perennial.TxscriptSighash.encode_txBody,
      ``Perennial.TxscriptSighash.uint64_ofBitVec_len,
      ``Perennial.TxscriptSighash.wpWriteTxInBuf,
      ``Perennial.TxscriptSighash.wpBtcEncodeBase,
      ``Perennial.TxscriptSighash.serializeNoWitnessContract_of,
      ``Perennial.TxscriptSighash.ofU8_compactSize_lt,
      ``Perennial.TxscriptSighash.ofU8_compactSize_16,
      ``Perennial.TxscriptSighash.ofU8_compactSize_32,
      ``Perennial.TxscriptSighash.ofU8_compactSize_64,
      ``Perennial.TxscriptSighash.wpPutUint16At,
      ``Perennial.TxscriptSighash.wpPutUint32At,
      ``Perennial.TxscriptSighash.wpPutUint64At,
      ``Perennial.TxscriptSighash.littleEndian_at,
      ``Perennial.TxscriptSighash.writeSpec_slicePrefix,
      ``Perennial.TxscriptSighash.wpWriteVarIntBuf,
      ``Perennial.TxscriptSighash.writeVarBytesBufContract_of,
      ``Perennial.TxscriptSighash.array32_of_slice,
      ``Perennial.TxscriptSighash.writeOutPointBufContract_of,
      ``Perennial.TxscriptSighash.writeTxOutBufContract_of] do
    let axioms ← liftCoreM (collectAxioms name)
    -- The repository's codec laws (`BtcLean.CompactSize`) carry
    -- `bv_decide` certificates; they reach `SighashContracts.ofStd` through the
    -- `Codec` instances the contract statements mention and are on the
    -- repository allowlist.
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
