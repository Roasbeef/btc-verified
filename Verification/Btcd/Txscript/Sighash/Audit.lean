import Txscript.Sighash.Hashcache
import Txscript.Sighash.WitnessV0
import Txscript.Sighash.NewTxSigHashes
import Txscript.Sighash.TaprootOpts
import Txscript.Sighash.TaprootSighash
import Txscript.Sighash.LegacySighash
import Txscript.Sighash.LegacyHash
import Txscript.Sighash.ContractsProved
import Lean

/-!
  # Axiom audit for the sighash triples

  Checks the transitive axiom dependencies of every sighash triple and helper
  against the repository's allowlist: `propext`, `Classical.choice`,
  `Quot.sound`, plus the natively checked `bv_decide` certificates that the
  repository's own codec proofs record (`AGENTS.md`). The trusted contracts
  (`SighashContracts`, `ScriptCryptoContracts`), the tokenizer's
  `LittleEndian` specs and
  `RemoveOpcodeRawCodeSepContract` are parameters of the theorems that use
  them, never axioms; `wpCalcSignatureHash` discharges the last from
  `wpRemoveOpcodeRaw` (`removeOpcodeRawCodeSepContract`).
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptSighash.ownBuffer_new,
      ``Perennial.TxscriptSighash.buffer_writeSpec,
      ``Perennial.TxscriptSighash.writeSpec_prefix,
      ``Perennial.TxscriptSighash.writeSpec_write,
      ``Perennial.TxscriptSighash.slice_array_dq,
      ``Perennial.TxscriptSighash.wpPutUint32, ``Perennial.TxscriptSighash.wpPutUint64,
      ``Perennial.TxscriptSighash.wpHashH,
      ``Perennial.TxscriptSighash.wpWriteTxOut, ``Perennial.TxscriptSighash.wpWriteOutPoint,
      ``Perennial.TxscriptSighash.wpWriteVarBytes,
      ``Perennial.TxscriptSighash.wpCalcHashPrevOuts,
      ``Perennial.TxscriptSighash.wpCalcHashSequence,
      ``Perennial.TxscriptSighash.wpCalcHashOutputs,
      ``Perennial.TxscriptSighash.wpCalcHashInputAmounts,
      ``Perennial.TxscriptSighash.wpCalcHashInputScripts,
      ``Perennial.TxscriptSighash.wpCalcWitnessSignatureHashRaw,
      ``Perennial.TxscriptSighash.ofU8_encode_uint32,
      ``Perennial.TxscriptSighash.ofU8_encode_uint64,
      ``Perennial.TxscriptSighash.anyoneCanPay_ofBitVec,
      ``Perennial.TxscriptSighash.isSingle_ofBitVec,
      ``Perennial.TxscriptSighash.isNone_ofBitVec,
      ``Perennial.TxscriptSighash.ofU8_serializeScriptCode_p2wpkh,
      ``BtcLean.Tx.length_witnesses,
      ``Perennial.TxscriptSighash.isNullOutPoint_eq,
      ``Perennial.TxscriptSighash.ownTxSigHashes_sigHashesV0,
      ``Perennial.TxscriptSighash.ownTxSigHashes_sigHashesV1,
      ``Perennial.TxscriptSighash.wpIsPayToTaproot,
      ``Perennial.TxscriptSighash.wpNewTxSigHashes,
      ``Perennial.TxscriptSighash.wpNewTxSigHashes_entries,
      ``Perennial.TxscriptSighash.sigHashesBuildable_allPrevOuts,
      ``Perennial.TxscriptSighash.spent_eq_of_agree,
      ``Perennial.TxscriptSighash.resolvedB_of_resolved,
      ``Perennial.TxscriptSighash.nonCoinbase_step,
      ``Perennial.TxscriptSighash.prevOutEntry_nil_iff,
      ``Perennial.TxscriptSighash.prevOutEntries_nil_iff,
      ``Perennial.TxscriptSighash.isValidHashType_ofNat,
      ``Perennial.TxscriptSighash.notMem_validHashTypes,
      ``Perennial.TxscriptSighash.extRel_set_annexHash,
      ``Perennial.TxscriptSighash.wpDefaultTaprootSighashOptions,
      ``Perennial.TxscriptSighash.wpWithBaseTapscriptVersion,
      ``Perennial.TxscriptSighash.wpHashB,
      ``Perennial.TxscriptSighash.wpWithAnnex,
      ``Perennial.TxscriptSighash.wpIsValidTaprootSigHash,
      ``Perennial.TxscriptSighash.wpWriteDigestExtensions,
      ``Perennial.TxscriptSighash.w32_eq_ofNat,
      ``Perennial.TxscriptSighash.acp_iff_aux,
      ``Perennial.TxscriptSighash.single3_iff_aux,
      ``Perennial.TxscriptSighash.none2_iff_aux,
      ``Perennial.TxscriptSighash.single31_iff_aux,
      ``Perennial.TxscriptSighash.byte_eq_aux,
      ``Perennial.TxscriptSighash.uint32_ofBitVec_W32,
      ``Perennial.TxscriptSighash.applyTapOpts_take_succ,
      ``Perennial.TxscriptSighash.wpCalcTaprootSignatureHashRaw,
      ``Perennial.TxscriptSighash.wpCalcTaprootSignatureHashRaw_any,
      ``Perennial.TxscriptSighash.read_codeSeparator,
      ``Perennial.TxscriptSighash.removeCodeSeparators_length_add,
      ``Perennial.TxscriptSighash.serializeScriptCode_removeCodeSeparators,
      ``Perennial.TxscriptSighash.encode_txIn,
      ``Perennial.TxscriptSighash.legacyPreimage_eq_encode,
      ``Perennial.TxscriptSighash.wpCalcSignatureHashSingleNoOutput,
      ``Perennial.TxscriptSighash.ownSlice_elems,
      ``Perennial.TxscriptSighash.bigSepL_zip_set,
      ``Perennial.TxscriptSighash.bigSepL_zip_snoc,
      ``Perennial.TxscriptSighash.wpShallowCopyTx,
      ``Perennial.TxscriptSighash.prefixMap_succ,
      ``Perennial.TxscriptSighash.prefixMap_all,
      ``Perennial.TxscriptSighash.prefixMap_const_take,
      ``Perennial.TxscriptSighash.parsesFully_eq_isSome_tokenize,
      ``Perennial.TxscriptSighash.bigSepL_zip_take,
      ``Perennial.TxscriptSighash.inputs_elems,
      ``Perennial.TxscriptSighash.outputs_elems,
      ``Perennial.TxscriptSighash.wpCalcSignatureHashMain,
      ``Perennial.TxscriptSighash.removeOpcodeRawCodeSepContract,
      ``Perennial.TxscriptSighash.wpCalcSignatureHash,
      ``Perennial.TxscriptSighash.SighashContracts.ofSnapshot] do
    let axioms ← liftCoreM (collectAxioms name)
    -- The repository's codec laws (`BtcLean.CompactSize`) carry
    -- `bv_decide` certificates; they reach these theorems through the `Codec`
    -- instances the statements mention and are on the repository allowlist.
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
