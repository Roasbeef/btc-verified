import EndToEnd
import TxscriptAsBool
import TxscriptScriptNum
import TxscriptStack
import Lean

/-!
  # Axiom audit for the single-kernel Go proofs

  `Audit.lean` audits the Perennial-side theorems in the two-kernel replay.
  This module audits the theorems that exist only in the single workspace,
  where the consensus rule and the Go triple are checked by one kernel. The
  allowlist is the repository's: `propext`, `Classical.choice`, `Quot.sound`.
  Perennial's Go semantics and the generated type layouts are typeclass
  parameters of each theorem, not axioms, so they appear in its type.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.wpIsFinalizedTransaction,
      ``Perennial.wpIsFinalizedTransaction_isLockTimeSatisfied,
      ``BtcVerified.Script.castToBool_of_zero_prefix,
      ``BtcVerified.Script.castToBool_of_all_zero,
      ``BtcVerified.Script.castToBool_ofBitVec_of_zero_prefix,
      ``Perennial.wpAsBool,
      ``BtcVerified.Script.ScriptNum.isMinimal_map_iff_getElem,
      ``Perennial.TxscriptNum.or_shiftLeft_eq_littleEndianValue_take_succ,
      ``Perennial.TxscriptNum.sint_eq_decode_of_sign_clear,
      ``Perennial.TxscriptNum.sint_neg_eq_decode_of_sign_set,
      ``Perennial.wpScriptError,
      ``Perennial.wpCheckMinimalDataEncoding,
      ``Perennial.wpMakeScriptNum,
      ``Perennial.wpPushByteArray] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
