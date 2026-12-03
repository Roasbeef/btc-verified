import Txscript.Crypto.Hash.Sha1
import Txscript.Crypto.Hash.Ripemd160
import Txscript.Crypto.Hash.Sha256Contracts
import Txscript.Crypto.Hash.Fips140
import Lean

/-!
  # Axiom audit for the hash leaves

  Checks the transitive axiom dependencies of the hash proofs against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`. The
  remaining assumptions (the environment fact `GodebugFips140NotOnly`, the
  package state `Fips140EnabledInit`, the RIPEMD-160 tables' initialisation
  `ripemdTables`, the code assumptions `crypto.sha1.Assumptions` and
  `Ripemd160Code`; for SHA-256 `GenericSha256Executed`,
  `RecordApprovedSpec`, `_K`'s contents (`sha256K`) and `Sha256Code`; for
  `chainhash.TaggedHash` the bodies of `TaggedHash` and `NewHash` and the
  tag cache `precomputedTagsSha256`) are hypotheses in each theorem's type,
  never axioms. The package-state ones (`ripemdTables`, `sha256K`,
  `precomputedTagsSha256`) are established by the translated package
  initialisation (`Txscript/Init/Audit.lean`).
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptCrypto.sha1SumContract_of,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.sha1Sum,
      ``Perennial.TxscriptCrypto.enforcedSpec_of,
      ``Perennial.TxscriptCrypto.fips140OnlyOffContract_of,
      ``Perennial.TxscriptHash.godebugFips140NotOnly_of_off,
      ``Perennial.TxscriptHash.wpFips140EnabledInit,
      ``Perennial.TxscriptHash.wpFips140Enforced,
      ``Perennial.TxscriptHash.wpFips140OnlyEnforced,
      ``Perennial.TxscriptHash.wpFips140OnlyEnforced_false,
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
      ``Perennial.TxscriptHash.S256Go.wpBlock,
      ``Perennial.TxscriptHash.S256Go.wpReset,
      ``Perennial.TxscriptHash.S256Go.wpNew,
      ``Perennial.TxscriptHash.S256Go.wpWrite,
      ``Perennial.TxscriptHash.S256Go.wpCheckSum,
      ``Perennial.TxscriptHash.S256Go.wpSum,
      ``Perennial.TxscriptHash.S256Go.wpSumNil,
      ``Perennial.TxscriptHash.S256Go.wpSumInto,
      ``Perennial.TxscriptHash.S256Go.sha256K_eq_roundConstants,
      ``Perennial.TxscriptHash.S256Go.wpHashNew,
      ``Perennial.TxscriptHash.S256Go.wpSum256,
      ``Perennial.TxscriptHash.S256Go.sum256Contract_of,
      ``Perennial.TxscriptHash.S256Go.sha256NewContract_of,
      ``Perennial.TxscriptHash.S256Go.digestSumNilContract_of,
      ``Perennial.TxscriptHash.S256Go.digestWriteSpec,
      ``Perennial.TxscriptHash.S256Go.wpDigestReset,
      ``Perennial.TxscriptHash.S256Go.wpDigestSum,
      ``Perennial.TxscriptHash.S256Go.wpHashSetBytes,
      ``Perennial.TxscriptHash.S256Go.newHashContract_of,
      ``Perennial.TxscriptHash.S256Go.chainhashTaggedHashContract_of,
      ``Perennial.TxscriptHash.S256Go.ScriptCryptoSha256.residual,
      ``Perennial.TxscriptHash.S256Go.ScriptCryptoSha256.contracts] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
