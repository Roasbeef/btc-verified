import Txscript.Crypto.Secp.EcdsaVerifyRS
import Txscript.Crypto.Secp.Limbs
import Txscript.Crypto.Secp.FieldBasic
import Txscript.Crypto.Secp.KeyParse
import Txscript.Crypto.Secp.Schnorr
import Txscript.Crypto.Secp.Taproot
import Txscript.Crypto.Secp.ScalarInverse
import Txscript.Crypto.Secp.Init
import Txscript.Crypto.Secp.Table
import Lean

/-!
  # Axiom audit for the secp256k1 proofs

  Checks the transitive axiom dependencies of the secp256k1 protocol proofs
  and their pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. The field, scalar and group contracts,
  the key parser contract, package state and the code assumptions are
  hypotheses in each theorem's type (`SecpEcdsaHyps`, `SecpSchnorrHyps`,
  `SecpTaprootHyps`), never axioms. The cofactor fact `SchnorrFacts` is a
  theorem (`schnorrFacts`).
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptSecp.ecdsaVerifyRSContract_of,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.ecdsaVerifyRS,
      ``Perennial.TxscriptSecp.wpECDSAVerifyRS,
      ``Perennial.TxscriptSecp.wpVerify,
      ``Perennial.TxscriptSecp.wpModNScalarToField,
      ``Perennial.TxscriptSecp.wpAsJacobian,
      ``Perennial.TxscriptSecp.wpNewSignature,
      ``Perennial.TxscriptSecp.wpBtcecNewSignature,
      ``Perennial.TxscriptSecp.wpBtcecParsePubKey,
      ``Perennial.TxscriptSecp.verify_eq_ofR,
      ``Perennial.TxscriptSecp.ofR_eq_false_of_test,
      ``Perennial.TxscriptSecp.affine_of_not_test,
      ``Perennial.TxscriptSecp.ofR_eq_check,
      ``Perennial.TxscriptSecp.jacRep_affine_isZero,
      ``Perennial.TxscriptSecp.limbsNat_eq_zero_iff,
      ``Perennial.TxscriptSecp.limbsNat_lt,
      ``Perennial.TxscriptSecp.limbsNat_inj,
      ``Perennial.TxscriptSecp.fvNat_eq_iff_limbs,
      ``Perennial.TxscriptSecp.wpFieldIsOdd,
      ``Perennial.TxscriptSecp.wpECDSAPubKeyParses,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.ecdsaPubKeyParses,
      ``Perennial.TxscriptSecp.and_one_eq_one_iff,
      ``BtcLean.Btcd.Secp.smul_onCurve,
      ``BtcLean.Btcd.Secp.ecdsa_xCheck,
      ``Perennial.TxscriptSecp.wpSchnorrParsePubKey,
      ``Perennial.TxscriptSecp.wpSchnorrPubKeyParse,
      ``Perennial.TxscriptSecp.wpIsOnCurve,
      ``Perennial.TxscriptSecp.wpToAffine,
      ``Perennial.TxscriptSecp.wpSerializeCompressed,
      ``Perennial.TxscriptSecp.wpSchnorrParseSignature,
      ``Perennial.TxscriptSecp.wpSchnorrVerifyInner,
      ``Perennial.TxscriptSecp.wpSchnorrSigVerify,
      ``Perennial.TxscriptSecp.wpSchnorrSignatureParseLeaf,
      ``Perennial.TxscriptSecp.wpSchnorrVerifyLeaf,
      ``Perennial.TxscriptSecp.verify_eq_core,
      ``Perennial.TxscriptSecp.schnorrCore_eq,
      ``Perennial.TxscriptSecp.schnorrFacts,
      ``Perennial.TxscriptSecp.schnorrPubKeyParseContract_of,
      ``Perennial.TxscriptSecp.schnorrSignatureParseContract_of,
      ``Perennial.TxscriptSecp.schnorrVerifyContract_of,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.schnorrPubKeyParse,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.schnorrSignatureParse,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.schnorrVerify,
      ``Perennial.TxscriptSecp.wpFieldSet,
      ``Perennial.TxscriptSecp.eq_scalarInv_of_mul,
      ``Perennial.TxscriptSecp.scalarInv_zero,
      ``Perennial.TxscriptSecp.fermatPrefix_succ,
      ``Perennial.TxscriptSecp.fermatWords_index,
      ``Perennial.TxscriptSecp.fermatWords_bit,
      ``Perennial.TxscriptSecp.wpScalarEquals,
      ``Perennial.TxscriptSecp.wpScalarZero,
      ``Perennial.TxscriptSecp.wpScalarSetInt,
      ``Perennial.TxscriptSecp.wpInverseFermat,
      ``Perennial.TxscriptSecp.wpInverseValChecked,
      ``Perennial.TxscriptSecp.wpInverseValNonConst,
      ``Perennial.TxscriptSecp.wpScalarSet,
      ``Perennial.TxscriptSecp.wpSecpNewPublicKey,
      ``Perennial.TxscriptSecp.wpBtcecNewPublicKey,
      ``Perennial.TxscriptSecp.eq_infinity_of_test,
      ``Perennial.TxscriptSecp.tweakOutcome_infinity,
      ``Perennial.TxscriptSecp.tweakOutcome_affine,
      ``Perennial.TxscriptSecp.wpTaprootOutputKeyFromTweak,
      ``Perennial.TxscriptSecp.wpTaprootOutputKey,
      ``Perennial.TxscriptSecp.taprootOutputKeyFromTweakContract_of,
      ``Perennial.TxscriptSecp.taprootOutputKeyContract_of,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.taprootOutputKey,
      ``Perennial.TxscriptCrypto.ScriptCryptoContracts.taprootOutputKeyFromTweak,
      ``Perennial.TxscriptSecp.gxBytes_natOfBytes,
      ``Perennial.TxscriptSecp.gyBytes_natOfBytes,
      ``Perennial.TxscriptSecp.orderBytes_natOfBytes,
      ``Perennial.TxscriptSecp.wpMakeJacobianG,
      ``Perennial.TxscriptSecp.wpMakeOrderAsFieldVal,
      ``Perennial.TxscriptSecp.affine_of_zinv,
      ``Perennial.TxscriptSecp.jacRep_affine_inj,
      ``Perennial.TxscriptSecp.prodZ_succ,
      ``Perennial.TxscriptSecp.prodZ_isUnit,
      ``Perennial.TxscriptSecp.window_ne_infinity,
      ``Perennial.TxscriptSecp.tableInv_step,
      ``Perennial.TxscriptSecp.wpJacobianSet,
      ``Perennial.TxscriptSecp.wpToAffineZ,
      ``Perennial.TxscriptSecp.wpWindowToAffine,
      ``Perennial.TxscriptSecp.wpComputeWindow,
      ``Perennial.TxscriptSecp.wpComputeBytePoints] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
