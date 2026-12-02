import Txscript.Crypto.Hash.Sha1
import Txscript.Crypto.Hash.Ripemd160
import Txscript.Crypto.Hash.Sha256Block
import Txscript.Crypto.Hash.Sha256Equiv
import Lean

/-!
  # Axiom audit for the hash leaves

  Checks the transitive axiom dependencies of the hash proofs against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`. The
  remaining assumptions (`Fips140OnlyOffContract`, the RIPEMD-160 tables'
  initialisation `ripemdTables`, the code assumptions `crypto.sha1.Assumptions`
  and `Ripemd160Code`; for SHA-256's block function the initialisation of
  `_K`, `sha256K`) are hypotheses in each theorem's type, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptCrypto.sha1SumContract_of,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.sha1Sum,
      ``Perennial.TxscriptCrypto.enforcedSpec_of,
      ``Perennial.TxscriptHash.Sha1Bridge.sha1_bv,
      ``Perennial.TxscriptHash.Sha1Bridge.compress_bv,
      ``Perennial.TxscriptHash.Sha1Bridge.pad_bv,
      ``Perennial.crypto.sha1.blockGeneric.wp_proof,
      ``Perennial.crypto.sha1.digest.Write.wp_proof,
      ``Perennial.crypto.sha1.digest.checkSum.wp_proof,
      ``Perennial.crypto.sha1.Sum.wp_proof,
      ``Perennial.TxscriptHash.wpRotateLeft32,
      ``Perennial.TxscriptHash.wpBEPutUint32,
      ``Perennial.TxscriptHash.wpBEPutUint64,
      ``Perennial.TxscriptHash.wpUnreachable,
      ``Perennial.TxscriptCrypto.ripemd160Contract_of,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.ripemd160,
      ``Perennial.TxscriptCrypto.ScriptCryptoResidual.contracts,
      ``Perennial.TxscriptHash.Ripe.ripemd160_bv,
      ``Perennial.TxscriptHash.Ripe.compress_bv,
      ``Perennial.TxscriptHash.Ripe.goTables_eq,
      ``Perennial.TxscriptHash.RipeGo.wpBlock,
      ``Perennial.TxscriptHash.RipeGo.wpWrite,
      ``Perennial.TxscriptHash.RipeGo.wpSum,
      ``Perennial.TxscriptHash.RipeGo.wpReset,
      ``Perennial.TxscriptHash.RipeGo.wpNew,
      ``Perennial.TxscriptHash.Sha256Bridge.sha256_bv,
      ``Perennial.TxscriptHash.Sha256Bridge.compress_bv,
      ``Perennial.TxscriptHash.Sha256Bridge.roundConstants_bv,
      ``Perennial.TxscriptHash.S256Go.wpBlockGeneric,
      ``Perennial.TxscriptHash.S256Go.wpBlock] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
