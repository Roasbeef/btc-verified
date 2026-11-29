import TxscriptAsBool
import TxscriptScriptNum
import TxscriptStack
import Lean

/-!
  # Axiom audit for the btcd fork's Script triples

  Checks the transitive axiom dependencies of the Script triples and their
  pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. Perennial's Go semantics, the generated
  type layouts and the function unfoldings are typeclass parameters, not
  axioms, so they appear in each theorem's type.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``BtcVerified.Script.castToBool_of_zero_prefix,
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
