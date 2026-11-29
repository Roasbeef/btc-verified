import BtcVerified
import Tests.CollisionScope
import Lean
/-!
  # Axiom audit

  `lake build` succeeds even when a proof uses `sorry` — it is only a warning.
  This file is what turns "it builds" into "it is proved": `#assert_axioms`
  fails elaboration if a registered constant depends on any axiom outside the
  standard three (`propext`, `Classical.choice`, `Quot.sound`) and the
  natively checked `bv_decide` LRAT certificates — in particular on
  `sorryAx`.

  Every headline theorem and codec instance must be registered here when its
  leaf lands. Auditing a `Codec` instance covers both of its law fields and
  everything they depend on.
-/

namespace Tests.AxiomAudit

open Lean Elab Command

set_option linter.hashCommand false

/-- The axioms a verified result may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `bv_decide` discharges each goal by SAT solving and records the natively
checked LRAT certificate as a per-declaration axiom named
`<decl>._native.bv_decide.ax_*`. Those proofs trust the SAT pipeline (solver +
native LRAT checker), which we accept; this recognizes them so the audit can
allow them while still rejecting `sorryAx` and any other stray axiom. The
match is on the exact last three name components (`._native.bv_decide.ax_*`),
not a substring, so an unrelated declaration whose name merely mentions
`bv_decide` cannot slip through. -/
def isBvDecideCertificate (ax : Name) : Bool :=
  match ax with
  | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
  | _ => false

/-- Fail elaboration if the named constant depends on any axiom outside
`allowedAxioms` (plus `bv_decide` certificates) — in particular on `sorryAx`. -/
elab "#assert_axioms " id:ident : command => do
  let name ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let bad := axioms.filter fun ax =>
    !allowedAxioms.contains ax && !isBvDecideCertificate ax
  unless bad.isEmpty do
    throwError "{name} depends on disallowed axioms: {bad.toList}"

/-! ## Rule composition and activation -/

#assert_axioms BtcVerified.Consensus.Rule.ext
#assert_axioms BtcVerified.Consensus.instPartialOrderRule
#assert_axioms BtcVerified.Consensus.instSemilatticeInfRule
#assert_axioms BtcVerified.Consensus.instOrderTopRule
#assert_axioms BtcVerified.Consensus.Rule.holds_inf
#assert_axioms BtcVerified.Consensus.Rule.check_inf
#assert_axioms BtcVerified.Consensus.Rule.holds_top
#assert_axioms BtcVerified.Consensus.Rule.check_top
#assert_axioms BtcVerified.Consensus.Rule.ofDecidable
#assert_axioms BtcVerified.Consensus.Rule.when
#assert_axioms BtcVerified.Consensus.Rule.atHeight
#assert_axioms BtcVerified.Consensus.Rule.atHeight_check_before
#assert_axioms BtcVerified.Consensus.Rule.atHeight_check_of_le
#assert_axioms BtcVerified.TxBody.lockTimeRule

#assert_axioms BtcVerified.Consensus.Rule.and
#assert_axioms BtcVerified.Consensus.Rule.all
#assert_axioms BtcVerified.Consensus.Rule.contramap
#assert_axioms BtcVerified.Consensus.Rule.all_le_of_mem
#assert_axioms BtcVerified.Consensus.Rule.all_nil
#assert_axioms BtcVerified.Consensus.Rule.all_cons
#assert_axioms BtcVerified.Consensus.Rule.all_append
#assert_axioms BtcVerified.Consensus.Rule.map_all
#assert_axioms BtcVerified.Consensus.Rule.inf_atHeight_holds_iff_left
#assert_axioms BtcVerified.TxBody.finalityRules
#assert_axioms BtcVerified.TxBody.lockTimeSatisfied_blockTime_of_medianTimePast
#assert_axioms BtcVerified.TxBody.finalityRules_holds_before
#assert_axioms BtcVerified.TxBody.finalityRules_holds_of_le
#assert_axioms BtcVerified.TxBody.finalityRules_check_before
#assert_axioms BtcVerified.TxBody.finalityRules_check_of_le

/-! ## Serialization -/

#assert_axioms BtcVerified.Serialize.encode_injective
#assert_axioms BtcVerified.Serialize.instCodecProd
#assert_axioms BtcVerified.Serialize.instCodecUInt8
#assert_axioms BtcVerified.Serialize.instCodecUInt16
#assert_axioms BtcVerified.Serialize.instCodecUInt32
#assert_axioms BtcVerified.Serialize.instCodecUInt64
#assert_axioms BtcVerified.Serialize.instCodecBitVec256
#assert_axioms BtcVerified.Serialize.instCodecBytes
#assert_axioms BtcVerified.Bytes.val_reverse
#assert_axioms BtcVerified.Bytes.reverse_reverse
#assert_axioms BtcVerified.Bytes.ofListExact?_eq_some_iff
#assert_axioms BtcVerified.Bytes.ofListExact?_isSome_iff
#assert_axioms BtcVerified.Bytes.ofListExact?_eq_none_iff
#assert_axioms BtcVerified.Bytes.ofListExact?_val
#assert_axioms BtcVerified.Bytes.ofListExact?_map_reverse
#assert_axioms BtcVerified.Bytes.ofListPadLeft?_eq_some_iff
#assert_axioms BtcVerified.Bytes.ofListPadRight?_eq_some_iff
#assert_axioms BtcVerified.Bytes.ofListPadLeft?_isSome_iff
#assert_axioms BtcVerified.Bytes.ofListPadRight?_isSome_iff
#assert_axioms BtcVerified.Bytes.ofListPadLeft?_eq_none_iff
#assert_axioms BtcVerified.Bytes.ofListPadRight?_eq_none_iff
#assert_axioms BtcVerified.Bytes.parts_of_ofListPadLeft?
#assert_axioms BtcVerified.Bytes.parts_of_ofListPadRight?
#assert_axioms BtcVerified.Bytes.head?_of_ofListPadLeft?
#assert_axioms BtcVerified.Bytes.getLast?_of_ofListPadRight?
#assert_axioms BtcVerified.Bytes.ofListPadLeft?_map_reverse
#assert_axioms BtcVerified.Bytes.ofListTruncateLeft?_eq_some_iff
#assert_axioms BtcVerified.Bytes.ofListTruncateRight?_eq_some_iff
#assert_axioms BtcVerified.Bytes.ofListTruncateLeft?_isSome_iff
#assert_axioms BtcVerified.Bytes.ofListTruncateRight?_isSome_iff
#assert_axioms BtcVerified.Bytes.ofListTruncateLeft?_eq_none_iff
#assert_axioms BtcVerified.Bytes.ofListTruncateRight?_eq_none_iff
#assert_axioms BtcVerified.Bytes.ofListTruncateLeft?_map_reverse
#assert_axioms BtcVerified.Bytes.ofListTruncateLeft?_of_ofListPadLeft?
#assert_axioms BtcVerified.Bytes.ofListTruncateRight?_of_ofListPadRight?
#assert_axioms BtcVerified.Bytes.ofList_left_exactly_one
#assert_axioms BtcVerified.Bytes.ofList_right_exactly_one
#assert_axioms BtcVerified.Bytes.ofListPad_isSome_eq
#assert_axioms BtcVerified.Bytes.ofListTruncate_isSome_eq
#assert_axioms BtcVerified.CompactSize.decode_encode
#assert_axioms BtcVerified.CompactSize.decode_canonical
#assert_axioms BtcVerified.CompactSize.encode_length_le
#assert_axioms BtcVerified.Serialize.instCodecCountedList

/-! ## Scripts -/

#assert_axioms BtcVerified.instCodecScript

/-! ## Transactions -/

#assert_axioms BtcVerified.instCodecOutPoint
#assert_axioms BtcVerified.instCodecTxIn
#assert_axioms BtcVerified.instCodecTxOut
#assert_axioms BtcVerified.instCodecTxBody
#assert_axioms BtcVerified.decodeTx_encodeTx
#assert_axioms BtcVerified.decodeTx_canonical
#assert_axioms BtcVerified.instCodecTx

/-! ## Blocks -/

#assert_axioms BtcVerified.instCodecBlockHeader
#assert_axioms BtcVerified.BlockHeader.encode_length
#assert_axioms BtcVerified.instCodecBlock

/-! ## Cryptography

  SHA-256 is a concrete computable `def`, not a verified theorem, but it is
  load-bearing — so the audit guards it against a stray `sorry` or a sneaked-in
  `native_decide`. Auditing `sha256d` covers `sha256` transitively. -/

#assert_axioms Tests.CollisionScope.global_collision_exists
#assert_axioms Tests.CollisionScope.global_collision_does_not_supply_scoped_collision
#assert_axioms Tests.CollisionScope.global_collision_does_not_supply_same_position_collision
#assert_axioms Tests.CollisionScope.txid_body_eq_of_no_relevant_collision
#assert_axioms BtcVerified.Collision.comp
#assert_axioms BtcVerified.CollisionResistant.injective
#assert_axioms BtcVerified.CollisionResistant.comp
#assert_axioms BtcVerified.Collision.comp_inner
#assert_axioms BtcVerified.CollisionResistant.of_comp
#assert_axioms BtcVerified.Sha256.sha256d
#assert_axioms BtcVerified.Sha256.sha256d_length
#assert_axioms BtcVerified.Sha256.collisionResistant_sha256d
#assert_axioms BtcVerified.Sha256.collisionResistant_sha256_of_sha256d
#assert_axioms BtcVerified.Sha256.collisionResistant_sha256_iff_sha256d
#assert_axioms BtcVerified.instCodecHash256
#assert_axioms BtcVerified.Hash256.encode_length

/-! ## Script hashes and secp256k1 -/

#assert_axioms BtcVerified.Sha1.sha1_length
#assert_axioms BtcVerified.Ripemd160.ripemd160_length
#assert_axioms BtcVerified.Hash160.hash160_length
#assert_axioms BtcVerified.Secp256k1.fieldPrime_eq
#assert_axioms BtcVerified.Secp256k1.natOfBytes_bytesOfNat
#assert_axioms BtcVerified.Secp256k1.Point.generator_onCurve
#assert_axioms BtcVerified.Secp256k1.Point.neg_onCurve
#assert_axioms BtcVerified.Secp256k1.liftX_onCurve
#assert_axioms BtcVerified.Secp256k1.liftX_hasEvenY
#assert_axioms BtcVerified.Secp256k1.parseSec1_onCurve
#assert_axioms BtcVerified.Secp256k1.parseSec1_serializeUncompressed
#assert_axioms BtcVerified.Secp256k1.taggedHash_length
#assert_axioms BtcVerified.Secp256k1.Schnorr.verify_eq_false_of_pubkey_length_ne
#assert_axioms BtcVerified.Secp256k1.Schnorr.verify_eq_false_of_sig_length_ne
#assert_axioms BtcVerified.Secp256k1.Der.isValidSignatureEncoding_append_singleton
#assert_axioms BtcVerified.Secp256k1.Der.length_le_of_isStrict
#assert_axioms BtcVerified.Secp256k1.Der.le_length_of_isStrict
#assert_axioms BtcVerified.Secp256k1.Der.isStrict_iff_parseStrict_isSome
#assert_axioms BtcVerified.Secp256k1.Der.parseLax_of_parseStrict
#assert_axioms BtcVerified.Secp256k1.Der.parseLax_eq_parseStrict
#assert_axioms BtcVerified.Secp256k1.Der.parseLax_lt
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verify_eq_false_of_r_eq_zero
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verify_eq_false_of_s_eq_zero
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verify_eq_false_of_le_r
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verify_eq_false_of_le_s
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verifyLowS_sub
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verifyEncoded_eq_verifyLowS
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verifyEncoded_eq_of_parseLax_sub
#assert_axioms BtcVerified.Secp256k1.Ecdsa.verifyEncoded_eq_false_of_not_isStrict


/-! ## Transaction ids -/

#assert_axioms BtcVerified.Tx.txid_binding
#assert_axioms BtcVerified.Tx.wtxid_binding
#assert_axioms BtcVerified.Tx.map_wtxid_binding
#assert_axioms BtcVerified.Tx.wtxid_legacy
#assert_axioms BtcVerified.Tx.wtxid_empty

/-! ## The chainstate -/

#assert_axioms Finmap.insert_erase
#assert_axioms BtcVerified.UtxoSet.lookup_spend_of_mem
#assert_axioms BtcVerified.UtxoSet.lookup_spend_of_notMem
#assert_axioms BtcVerified.UtxoSet.spend_perm
#assert_axioms BtcVerified.UtxoSet.mem_spend
#assert_axioms BtcVerified.UtxoSet.lookup_create_of_notMem
#assert_axioms BtcVerified.UtxoSet.lookup_create_of_mem
#assert_axioms BtcVerified.UtxoSet.mem_create
#assert_axioms BtcVerified.UtxoSet.totalValue_insert
#assert_axioms BtcVerified.UtxoSet.totalValue_erase
#assert_axioms BtcVerified.UtxoSet.totalValue_spend
#assert_axioms BtcVerified.UtxoSet.totalValue_create
#assert_axioms BtcVerified.UtxoSet.lookup_apply_of_mem_creates
#assert_axioms BtcVerified.UtxoSet.lookup_apply_output
#assert_axioms BtcVerified.UtxoSet.lookup_apply_of_mem_spends
#assert_axioms BtcVerified.UtxoSet.lookup_apply_of_notMem
#assert_axioms BtcVerified.UtxoSet.totalValue_apply

/-! ## Block hashes -/

#assert_axioms BtcVerified.BlockHeader.hash_binding

/-! ## The chain -/

#assert_axioms BtcVerified.Chain.toList_append
#assert_axioms BtcVerified.Chain.isChain_toList
#assert_axioms BtcVerified.Chain.tip_commits_prefix
#assert_axioms BtcVerified.Chain.tip_commits

/-! ## Consensus: transaction premises -/

#assert_axioms BtcVerified.Tx.isWellFormed_iff
#assert_axioms BtcVerified.Tx.coinbaseWellFormed_iff
#assert_axioms BtcVerified.Tx.strippedSize_bound_iff_core
#assert_axioms BtcVerified.Tx.WellFormed.outputs_length_le
#assert_axioms BtcVerified.Coin.isMature_iff
#assert_axioms BtcVerified.Consensus.LockTime.isPast_iff
#assert_axioms BtcVerified.Consensus.LockTime.ofUInt32_past_iff
#assert_axioms BtcVerified.TxBody.isLockTimeSatisfied_iff
#assert_axioms BtcVerified.TxBody.lockTimeSatisfied_iff_core
#assert_axioms BtcVerified.Tx.spentCoins_aligned
#assert_axioms BtcVerified.Tx.spentCoins_length
#assert_axioms BtcVerified.Tx.isAdmissible_iff
#assert_axioms BtcVerified.Tx.creates_do_not_overwrite_after_spend
#assert_axioms BtcVerified.UtxoSet.totalValue_apply_of_admissible
#assert_axioms BtcVerified.UtxoSet.totalValue_apply_le_of_admissible
#assert_axioms BtcVerified.UtxoSet.applyChecked_eq_some_iff

/-! ## The merkle tree -/

#assert_axioms BtcVerified.Merkle.combine_binding
#assert_axioms BtcVerified.Merkle.root_binding_of_length_eq
#assert_axioms BtcVerified.Merkle.root_binding_of_canonical
#assert_axioms BtcVerified.Block.merkleCommits

/-! ## The witness commitment -/

#assert_axioms BtcVerified.witnessCommitment_binding
#assert_axioms BtcVerified.Block.witnessRoot_binding
#assert_axioms BtcVerified.Block.witnessCommits_binding
#assert_axioms BtcVerified.Block.witnessCommits

/-! ## btcd absolute finality -/

#assert_axioms BtcVerified.Impl.Btcd.rangeIndex_progress
#assert_axioms BtcVerified.Impl.Btcd.rangeIndex_wellFounded
#assert_axioms BtcVerified.Impl.Btcd.scanSequences_bounded
#assert_axioms BtcVerified.Impl.Btcd.scanSequences_result
#assert_axioms BtcVerified.Impl.Btcd.finality_eq_isLockTimeSatisfied
#assert_axioms BtcVerified.Impl.Btcd.RiscV.executesFinality
#assert_axioms BtcVerified.Impl.Btcd.RiscV.returns_isLockTimeSatisfied

/-! ## Script tokenization and the linked btcd separator -/

#assert_axioms BtcVerified.Script.Token.read_consumes
#assert_axioms BtcVerified.Script.Token.read_progress
#assert_axioms BtcVerified.Script.castToBool_zero_cons
#assert_axioms BtcVerified.Script.castToBool_zeros
#assert_axioms BtcVerified.Script.castToBool_negative_zero
#assert_axioms BtcVerified.Script.castToBool_nonzero_prefix
#assert_axioms BtcVerified.Script.castToBool_false_iff
#assert_axioms BtcVerified.Script.ScriptNum.decode_encode
#assert_axioms BtcVerified.Script.ScriptNum.isMinimal_encode
#assert_axioms BtcVerified.Script.ScriptNum.encode_decode_of_isMinimal
#assert_axioms BtcVerified.Script.ScriptNum.isMinimal_iff_exists_encode
#assert_axioms BtcVerified.Script.ScriptNum.encode_injective
#assert_axioms BtcVerified.Script.ScriptNum.encode_length_le
#assert_axioms BtcVerified.Script.ScriptNum.abs_decode_lt
#assert_axioms BtcVerified.Script.ScriptNum.castToBool_eq_decide_decode_ne_zero
#assert_axioms BtcVerified.Script.ScriptNum.read_eq_some_iff
#assert_axioms BtcVerified.Script.ScriptNum.read_eq_none_iff
#assert_axioms BtcVerified.Script.ScriptNum.abs_lt_of_read_eq_some
#assert_axioms BtcVerified.Script.ScriptNum.encode_eq_of_read_true_eq_some
#assert_axioms BtcVerified.Script.Sighash.findAndDelete_nil
#assert_axioms BtcVerified.Script.Sighash.findAndDelete_of_not_infix
#assert_axioms BtcVerified.Script.Sighash.findAndDelete_self
#assert_axioms BtcVerified.Script.Sighash.findAndDelete_length_le
#assert_axioms BtcVerified.Script.Sighash.legacy_of_length_le_index
#assert_axioms BtcVerified.Script.Sighash.legacy_single_bug
#assert_axioms BtcVerified.Script.Sighash.legacy_eq_digest
#assert_axioms BtcVerified.Script.Sighash.legacy_eq_of_inputCommitments
#assert_axioms BtcVerified.Script.Sighash.legacy_anyoneCanPay_eq
#assert_axioms BtcVerified.Script.Sighash.legacy_none_eq
#assert_axioms BtcVerified.Script.Sighash.legacy_single_eq
#assert_axioms BtcVerified.Script.Sighash.witnessV0_eq_digest
#assert_axioms BtcVerified.Script.Sighash.witnessV0Preimage_eq
#assert_axioms BtcVerified.Script.Sighash.witnessV0_eq_of_inputCommitments
#assert_axioms BtcVerified.Script.Sighash.witnessV0_anyoneCanPay_eq
#assert_axioms BtcVerified.Script.Sighash.witnessV0_none_eq
#assert_axioms BtcVerified.Script.Sighash.witnessV0_single_eq
#assert_axioms BtcVerified.Script.Taproot.tapLeafHash_length
#assert_axioms BtcVerified.Script.Taproot.tapBranchHash_comm
#assert_axioms BtcVerified.Script.Taproot.tapTweak_length
#assert_axioms BtcVerified.Script.Taproot.ControlBlock.parse_isSome_iff
#assert_axioms BtcVerified.Script.Taproot.verifyScriptPath_eq_true_iff
#assert_axioms BtcVerified.Script.Taproot.annex?_eq_some_iff
#assert_axioms BtcVerified.Script.Sighash.Taproot.taproot_eq_some
#assert_axioms BtcVerified.Script.Sighash.Taproot.taproot_eq_none_of_not_messageDefined
#assert_axioms BtcVerified.Script.Sighash.Taproot.taproot_eq_none_of_isValidHashType_eq_false
#assert_axioms BtcVerified.Script.Sighash.Taproot.taproot_anyoneCanPay_eq
#assert_axioms BtcVerified.Script.Sighash.Taproot.taproot_none_eq
#assert_axioms BtcVerified.Script.Interpreter.eval_nil
#assert_axioms BtcVerified.Script.Interpreter.eval_of_length_gt
#assert_axioms BtcVerified.Script.Interpreter.eval_stackCount_le
#assert_axioms BtcVerified.Script.Interpreter.eval_fits
#assert_axioms BtcVerified.Script.Interpreter.run_fits
#assert_axioms BtcVerified.Script.Interpreter.eval_congr_checker
#assert_axioms BtcVerified.Script.Interpreter.eval_directPush
#assert_axioms BtcVerified.Script.Interpreter.eval_dup_drop
#assert_axioms BtcVerified.Script.Interpreter.run_skipped
#assert_axioms BtcVerified.Script.Interpreter.run_zero_if_endIf
#assert_axioms BtcVerified.Script.SpendContext.checkEcdsa_nil
#assert_axioms BtcVerified.Script.SpendContext.checkSchnorrSignature_eq_ok_iff
#assert_axioms BtcVerified.Script.SpendContext.checkLockTime_final
#assert_axioms BtcVerified.Script.SpendContext.checkSequence_version_lt
#assert_axioms BtcVerified.Script.scriptCheck_of_length_ne
#assert_axioms BtcVerified.Script.scriptCheck_of_length_le_index
#assert_axioms BtcVerified.Script.scriptCheck_eq
#assert_axioms BtcVerified.Script.verifyLegacy_eq_ok_iff
#assert_axioms BtcVerified.Script.verifyScript_none
#assert_axioms BtcVerified.Script.verifyScript_none_witness
#assert_axioms BtcVerified.Script.verifyScript_v0_wrongLength
#assert_axioms BtcVerified.Script.verifyWitnessProgram_upgradable
#assert_axioms BtcVerified.Script.verifyScript_upgradable
#assert_axioms BtcVerified.Script.verifyWitnessProgram_keyPath_eq_ok_iff
#assert_axioms BtcVerified.Script.verifyWitnessProgram_opSuccess
#assert_axioms BtcVerified.Script.findAndDelete_eq_sighash_findAndDelete
#assert_axioms BtcVerified.Script.isValidSignatureEncoding_eq_der
#assert_axioms BtcVerified.Script.read_of_isOpSuccess
#assert_axioms BtcVerified.Script.OpSuccessScan.scan_eq_iff
#assert_axioms BtcVerified.Script.OpSuccessScan.scan_eq_found_iff
#assert_axioms BtcVerified.Script.CodeSeparator.executed_byteAfter
#assert_axioms BtcVerified.Script.CodeSeparator.executed_tapPosition
#assert_axioms BtcVerified.Impl.Btcd.RiscV.CodeSeparator.returns_executed
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.stopped_iff_error_or_empty
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.reaches_stopping_or_opcode
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.returns_false_of_stopped
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.advances_ordinal_before_lookup
#assert_axioms BtcVerified.Impl.Btcd.RiscV.OpcodeTable.width_eq
#assert_axioms BtcVerified.Impl.Btcd.RiscV.OpcodeTable.read_of_width_one
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.lookup_selects_width
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.entry_selects_width
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.oneByte_barrier_choice
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.oneByte_fills_barrier
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.oneByte_epilogue
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.ReturnedOne.scriptView
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.returns_one_of_barrier_disabled
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.enters_reservation
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.reaches_flush_of_short
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.selects_flush_path
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.returns_flush_of_dying
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.reaches_systemStack_of_nonpositive
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SystemStack.reaches_callback_on_system_stack
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SystemStack.read_saved_schedule
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SystemStack.reaches_callback_on_user_stack
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SystemStack.returns_from_callback
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Callback.calls_buffer_processor
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Callback.returns_from_processor
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.reaches_capacity_branch
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.resets_buffer_cursor
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.reaches_cursor_reset
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.selects_shading_path
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.zero_shade_reaches_scan_header
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.skips_first_zero_word
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.skips_zero_word
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.three_zero_words_reach_exit
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.zero_shade_saved_frame
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.calls_from_zero_scan_exit
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.three_zero_words_reach_call
#assert_axioms
  BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Work.three_zero_words_reach_call_with_saved_frame
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.calls_constructor
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.Constructor.returns_initialized
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.Constructor.read_resultMemory
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.calls_map_with_opcode
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.calls_next
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.copied_fields
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.read_copyMemory
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.returns_false_of_empty
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapLookup.calls_byte_hasher
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ByteHash.returns_byte_hash
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.Hash8.returns_hash
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapLookup.hashes_opcode_before_probe
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.Directory.starts_first_probe
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch.arrives_with_mask
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch.matching_lane_set
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch.mask_eq_zero_iff
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch.borrow_marks_unequal_lane
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey.exists_lowest_lane
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey.remaining_eq_clear
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey.remaining_lt
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey.remaining_high_bits
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe.first_group_hit
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe.first_match_lowest
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe.read_hitMemory
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey.returns_byte_equality
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeKey.checks_candidate
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeMiss.vacant_iff
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeMiss.returns_miss
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeMiss.retries_group
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe.reaches_candidate_loop
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe.first_group_miss
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.FirstProbe.read_memory
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.masked_update
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.retry_visits_next
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupEntry.saved_arguments
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupEntry.reaches_probe
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupReturn.first_group_miss
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.LookupReturn.first_group_hit
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.returns_false
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.returns_false_for_0x54
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.OneHit.returns_true
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ScanCollision.returns_false
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ScanCollision.returns_false_for_0x54
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.calls_map_with_first_token
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.enters_first_next
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.GroupMatch.candidate_lane_occupied
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.singleton_tag
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.replay_collision
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash.reaches_hash_descriptor
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash.descriptor_calls_hasher
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash.calls_hasher
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignHash.hashes_key_before_insert
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignTableEntry.selects_first_table
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignEmptyGroup.reaches_empty_vacancy_search
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignVacancy.reaches_growth_available
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignSlot.calls_first_key_copy
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.AssignFirstCopyCall.reaches_first_key_copy
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.TypedCopy.calls_runtime_typed_copy
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy.calls_one_byte_memmove
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.Memmove.copies_one_byte_and_returns
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.Memmove.copies_one_byte_forward_and_returns
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy.returns_after_memmove
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy.copies_one_byte_and_returns
#assert_axioms BtcVerified.Impl.Btcd.RiscV.decode16_direct_push_alu
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_reaches_payload
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_reaches_cursor
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_reaches_barrier_choice
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_publishes_length
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_publishes_pointer
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_success_return
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_finishes
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_independent_read
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.cursorFlag
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.recordWidth
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.lengthFlag
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.savedReturn
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.directPushTwo_finishes_from_entry
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.visits_once
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.reaches_vacancy
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapKeys.contains_eq
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapKeys.exists_mapped_key_iff
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapInit.starts_at_zero
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapInit.calls_assign
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapInit.advances_after_assign
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.MapInit.publishes_without_barrier
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.returns_false_after_next
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.returns_true_after_lookup
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.retries_after_lookup
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.lookup_refines_scan
#assert_axioms BtcVerified.Impl.Btcd.RiscV.SuccessScan.next_stop_refines_scan
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.reserves_three
#assert_axioms BtcVerified.Impl.Btcd.RiscV.WriteBarrier.returns_from_trampoline
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.read_after_barrier_token
#assert_axioms BtcVerified.Impl.Btcd.RiscV.Tokenizer.returns_one_of_barrier_room

/-! ## Bitcoin Core's ComputeMerkleRoot -/

#assert_axioms BtcVerified.Impl.BitcoinCore.computeRoot_eq_root
#assert_axioms BtcVerified.Impl.BitcoinCore.computeMerkleRoot_fst
#assert_axioms BtcVerified.Impl.BitcoinCore.canonical_of_not_mutated
#assert_axioms BtcVerified.Impl.BitcoinCore.eq_of_computeMerkleRoot_eq_of_not_mutated

/-! ## Packed codecs

  Auditing a `PackedCodec` instance covers both of its agreement laws —
  packed encode and decode compute exactly what the spec codec computes —
  and everything they depend on.
-/

#assert_axioms ByteSlice.toList_eq
#assert_axioms BtcVerified.Packed.PackedCodec.toList_encode
#assert_axioms BtcVerified.Packed.PackedCodec.abstractParse_decode_toByteArray
#assert_axioms BtcVerified.Packed.instPackedCodecProd
#assert_axioms BtcVerified.Packed.instPackedCodecUInt8
#assert_axioms BtcVerified.Packed.instPackedCodecUInt16
#assert_axioms BtcVerified.Packed.instPackedCodecUInt32
#assert_axioms BtcVerified.Packed.instPackedCodecUInt64
#assert_axioms BtcVerified.Packed.instPackedCodecBitVec256
#assert_axioms BtcVerified.Packed.instPackedCodecBytes
#assert_axioms BtcVerified.Packed.abstractParse_readCompactSize
#assert_axioms BtcVerified.Packed.toList_pushCompactSize
#assert_axioms BtcVerified.Packed.instPackedCodecCountedList
#assert_axioms BtcVerified.Packed.instPackedCodecCountedListBytes
#assert_axioms BtcVerified.Packed.instPackedCodecOutPoint
#assert_axioms BtcVerified.Packed.instPackedCodecScript
#assert_axioms BtcVerified.Packed.instPackedCodecTxIn
#assert_axioms BtcVerified.Packed.instPackedCodecTxOut
#assert_axioms BtcVerified.Packed.instPackedCodecTxBody
#assert_axioms BtcVerified.Packed.abstractParse_readTx
#assert_axioms BtcVerified.Packed.toList_pushTx
#assert_axioms BtcVerified.Packed.instPackedCodecTx
#assert_axioms BtcVerified.Packed.instPackedCodecBlockHeader
#assert_axioms BtcVerified.Packed.instPackedCodecBlock
#assert_axioms BtcVerified.Packed.abstractParse_decodeBlock
#assert_axioms BtcVerified.Packed.toList_encodeBlock

/-! ## BitVM -/

#assert_axioms BtcVerified.BitVM.BitCommitment.openings_with_distinct_bits_are_distinct
#assert_axioms BtcVerified.BitVM.BitCommitment.commitment_verifies_against_original_opening
#assert_axioms BtcVerified.BitVM.BitCommitment.equivocation_refutes_collision_resistance
#assert_axioms BtcVerified.BitVM.BitCommitment.CollisionResistance.nonEquivocation
#assert_axioms BtcVerified.BitVM.BitCommitment.NonEquivocation.binding
#assert_axioms BtcVerified.BitVM.BitCommitment.CollisionResistance.binding

end Tests.AxiomAudit
