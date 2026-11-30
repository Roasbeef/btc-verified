import Txscript.Taproot.Commitment
import Txscript.Taproot.KeySpend
import Lean

/-!
  # Axiom audit for the Taproot commitment triples

  Checks the transitive axiom dependencies of every theorem in this directory
  against the repository's allowlist: `propext`, `Classical.choice`,
  `Quot.sound`, plus the natively checked `bv_decide` certificates that the
  repository's own codec proofs record (`AGENTS.md`). The trusted contracts
  (`TaprootVerifyContracts`, `ScriptCryptoContracts`, `SighashContracts`,
  `BytesEqualContract`, and for the key path `SigDeps` and `TapSigDeps`) and
  the instance arguments for the opaque `TapscriptLeafVersion` are parameters
  of the theorems that use them, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptTaproot.tapLeafHash_eq_taggedHashBytes,
      ``Perennial.TxscriptTaproot.tapBranchHash_eq_taggedHashBytes,
      ``Perennial.TxscriptTaproot.TaprootVerifyContracts.val_leafOfByte,
      ``Perennial.TxscriptTaproot.bytesLe_toU8_iff,
      ``Perennial.TxscriptTaproot.compareResult_pos_iff,
      ``Perennial.TxscriptTaproot.wpTapLeafHash,
      ``Perennial.TxscriptTaproot.wpTapBranchHash,
      ``Perennial.TxscriptTaproot.proofNodes_getElem?,
      ``Perennial.TxscriptTaproot.merkleRootOfPath_take_succ,
      ``Perennial.TxscriptTaproot.wpTapscriptRootHash,
      ``Perennial.TxscriptTaproot.validLength_iff_go,
      ``Perennial.TxscriptTaproot.parseFieldsSpec_eq_none_of_length,
      ``Perennial.TxscriptTaproot.parse_path_eq_proofNodes,
      ``Perennial.TxscriptTaproot.parse_toU8_cons,
      ``Perennial.TxscriptTaproot.ofBitVec_and_fe,
      ``Perennial.TxscriptTaproot.decide_and_one,
      ``Perennial.TxscriptTaproot.srem_sub_eq_zero_iff,
      ``Perennial.TxscriptTaproot.wpParseControlBlockFields,
      ``Perennial.TxscriptTaproot.tweakPubKey_eq_none_of_outcome,
      ``Perennial.TxscriptTaproot.goScriptPath_iff,
      ``Perennial.TxscriptTaproot.wpVerifyTaprootLeafCommitmentFields,
      ``Perennial.TxscriptTaproot.wpTaprootSigVerifierVerify] do
    let axioms ← liftCoreM (collectAxioms name)
    -- The repository's codec laws (`BtcVerified.CompactSize`) carry
    -- `bv_decide` certificates; they reach these theorems through the `Codec`
    -- instances the statements mention and are on the repository allowlist.
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
