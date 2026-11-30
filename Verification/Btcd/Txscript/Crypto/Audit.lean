import Txscript.Crypto.Hashes
import Txscript.Crypto.Ecdsa
import Txscript.Crypto.Scalar
import Txscript.Crypto.ScalarRange
import Txscript.Crypto.NormalizeS
import Txscript.Crypto.LaxDer
import Txscript.Crypto.HighS
import Lean

/-!
  # Axiom audit for the cryptographic boundary triples

  Checks the transitive axiom dependencies of the boundary triples and their
  pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. The trusted contracts are
  fields of `ScriptCryptoContracts` and appear as a hypothesis in each
  theorem's type, never as an axiom.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptCrypto.wpScalarBelowOrder,
      ``Perennial.TxscriptCrypto.wpScalarInRange,
      ``Perennial.TxscriptCrypto.wpNormalizeS,
      ``Perennial.TxscriptCrypto.wpParseDERLax,
      ``Perennial.TxscriptCrypto.wpECDSASignatureParses,
      ``Perennial.TxscriptCrypto.wpECDSAVerify,
      ``Perennial.TxscriptCrypto.wpSha256,
      ``Perennial.TxscriptCrypto.wpSha1,
      ``Perennial.TxscriptCrypto.wpDoubleHashH,
      ``Perennial.TxscriptCrypto.wpHash256,
      ``Perennial.TxscriptCrypto.wpHash160,
      ``Perennial.TxscriptCrypto.wpTaggedHash,
      ``Perennial.TxscriptCrypto.wpTaggedHash_string,
      ``Perennial.TxscriptCrypto.wpTapTweakHash,
      ``Perennial.TxscriptCrypto.wpIsHighS,
      ``Perennial.TxscriptCrypto.tweakOutcome_iff_tweakPubKey,
      ``Perennial.TxscriptCrypto.sint_shiftLeft_8_add,
      ``Perennial.TxscriptCrypto.and_128_eq_zero_iff,
      ``BtcLean.Btcd.ScriptCrypto.verifyEncoded_false_eq,
      ``BtcLean.Btcd.ScriptCrypto.ecdsaSignatureParses_eq,
      ``BtcLean.Btcd.ScriptCrypto.scalarInRange_bytesOfNat,
      ``BtcLean.Btcd.ScriptCrypto.normalizeS_mem,
      ``BtcLean.Btcd.ScriptCrypto.laxValues_eq_of_digits,
      ``BtcLean.Btcd.ScriptCrypto.dropWhile_window_of_zeros,
      ``BtcLean.Btcd.ScriptCrypto.subtract_step,
      ``BtcLean.Btcd.ScriptCrypto.bytesOfNat_natOfBytes,
      ``BtcLean.Btcd.ScriptCrypto.tweakPubKey_eq_some_iff,
      ``BtcLean.Btcd.ScriptCrypto.schnorrSigParses_of_verify,
      ``BtcLean.Btcd.ScriptCrypto.parseXOnly_isSome_of_verify,
      ``BtcLean.Btcd.ScriptCrypto.groupOrderBytes_eq,
      ``BtcLean.Btcd.ScriptCrypto.halfOrderBytes_eq] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
