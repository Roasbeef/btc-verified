import Blockchain.ValidateInput
import Blockchain.ValidateInputMinimal
import Blockchain.ValidateInputStandard
import Blockchain.Flags
import Blockchain.HashCache
import Blockchain.FlagWord
import Blockchain.Activation
import Blockchain.Validator
import Blockchain.ValidatorTx
import Lean

/-!
  # Axiom audit for the per-input check

  Checks the transitive axiom dependencies of every theorem and instance of
  `Blockchain/` against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`, plus the natively checked `bv_decide`
  certificates that the repository's `Codec` laws record. The outpoint key
  contract (`OutPointKeyContract`), the error builders (`ErrorBuilders`), the
  type facts of `UtxoViewpoint` (`UtxoViewpointFacts`), the callee
  hypotheses of `ExecHyps`, `runtime.NumCPU` (`NumCPUSpec`) and the segwit
  activation facts (`Activation.SegwitStateFact`, `Activation.SegwitParams`)
  are hypotheses of the theorems, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Perennial.BlockchainCheck.txValidateItem_fields,
      ``Perennial.BlockchainCheck.UtxoViewpoint_fields,
      ``Perennial.BlockchainCheck.UtxoEntry_fields,
      ``Perennial.BlockchainCheck.Tx_fields,
      ``Perennial.BlockchainCheck.length_of_coins,
      ``Perennial.BlockchainCheck.coin_of_coins,
      ``Perennial.BlockchainCheck.fetcherAgrees_of_coins,
      ``Perennial.BlockchainCheck.allResolve_of_coins,
      ``Perennial.BlockchainCheck.entryRep_persistent,
      ``Perennial.BlockchainCheck.ownUtxoView_persistent,
      ``Perennial.BlockchainCheck.wpUtxoEntryPkScript,
      ``Perennial.BlockchainCheck.wpUtxoEntryAmount,
      ``Perennial.BlockchainCheck.wpLookupEntry,
      ``Perennial.BlockchainCheck.wpUtxoViewFetchPrevOutput,
      ``Perennial.BlockchainCheck.fetcherSpec_utxoView,
      ``Perennial.BlockchainCheck.notNull_of_vout,
      ``Perennial.BlockchainCheck.wpTxMsgTx,
      ``Perennial.BlockchainCheck.itemRep_persistent,
      ``Perennial.BlockchainCheck.item_input,
      ``Perennial.BlockchainCheck.wpValidateInput,
      ``Perennial.BlockchainCheck.wpValidateInput_minimal,
      ``Perennial.BlockchainCheck.witness_bip16_standardVerifyFlags,
      ``Perennial.BlockchainCheck.flagsOf_standardVerifyFlags,
      ``Perennial.BlockchainCheck.wpValidateInput_standard,
      ``Perennial.BlockchainCheck.wpValidateInput_noCache,
      ``Perennial.BlockchainCheck.hasFlagBit_eq_false_of_outside,
      ``Perennial.BlockchainCheck.policyOff_of_blockFlags,
      ``Perennial.BlockchainCheck.inputLookups_of_coins,
      ``Perennial.BlockchainCheck.wpNewTxSigHashes_view,
      ``Perennial.BlockchainCheck.ownHashCache_of_built,
      ``Perennial.BlockchainCheck.blockFlagWord_mask,
      ``Perennial.BlockchainCheck.policyOff_blockFlagWord,
      ``Perennial.BlockchainCheck.flagsOf_blockFlagWord,
      ``Perennial.BlockchainCheck.witness_bip16_blockFlagWord,
      ``Perennial.BlockchainCheck.wpBlockScriptFlags,
      ``Perennial.BlockchainCheck.itemIndicesBelow_succ,
      ``Perennial.BlockchainCheck.itemIndicesBelow_length,
      ``Perennial.BlockchainCheck.mem_itemIndicesBelow,
      ``Perennial.BlockchainCheck.sint_W64_toNat,
      ``Perennial.BlockchainCheck.ownMsgTx_inputs,
      ``Perennial.BlockchainCheck.wpTxValidateItems,
      ``Perennial.BlockchainCheck.wpValidateItems,
      ``Perennial.BlockchainCheck.wpValidateItems_of,
      ``Perennial.BlockchainCheck.wpValidateTxInputs_of,
      ``Perennial.BlockchainCheck.itemIndices_facts,
      ``Perennial.BlockchainCheck.wpValidateTxInputs,
      ``Perennial.BlockchainCheck.wpValidateTxInputs_minimal,
      ``Perennial.BlockchainCheck.wpValidateTxInputs_standard,
      ``Perennial.BlockchainCheck.all_mem_of_nodup,
      ``Perennial.BlockchainCheck.alloc_tokens_aux,
      ``Perennial.BlockchainCheck.alloc_tokens,
      ``Perennial.BlockchainCheck.toks_split,
      ``Perennial.BlockchainCheck.tok_not_mem,
      ``Perennial.BlockchainCheck.wpSendResult,
      ``Perennial.BlockchainCheck.wpValidateHandler,
      ``Perennial.BlockchainCheck.wpNewTxValidator,
      ``Perennial.BlockchainCheck.wpTxValidatorValidate,
      ``Perennial.BlockchainCheck.wpValidateItemsConcurrent,
      ``Perennial.BlockchainCheck.wpValidateTxInputs_block,
      ``Perennial.BlockchainCheck.wpValidateItemsConcurrent_block,
      ``Perennial.BlockchainCheck.Activation.countGe_med,
      ``Perennial.BlockchainCheck.Activation.le_med_of_countGe,
      ``Perennial.BlockchainCheck.Activation.mtp_step,
      ``Perennial.BlockchainCheck.Activation.mtp_mono,
      ``Perennial.BlockchainCheck.Activation.bip16_of_started,
      ``Perennial.BlockchainCheck.Activation.enforceBIP0016_of_enforceSegWit,
      ``Perennial.BlockchainCheck.Activation.witness_bip16_blockFlagWord_of_chain,
      ``Perennial.BlockchainCheck.ownTxSigHashes_of_body,
      ``Perennial.BlockchainCheck.ownTxSigHashes_nonnull,
      ``Perennial.BlockchainCheck.outOf_map,
      ``Perennial.BlockchainCheck.outOf_inputs,
      ``Perennial.BlockchainCheck.hashCacheEntry_of_built,
      ``Perennial.BlockchainCheck.ownHashCache_of_entry,
      ``Perennial.BlockchainCheck.txValidator_typed_pointsto] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
