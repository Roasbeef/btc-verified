import Txscript.Crypto.Secp.Arith

/-!
  # What the ECDSA verification leaf rests on

  `SecpEcdsaHyps` is what `ScriptCryptoContracts` assumes in place of the
  former `ECDSAVerifyRSContract` and `ECDSAPubKeyParsesContract`
  (`EcdsaVerifyRS.lean` and `KeyParse.lean` prove them from it):

  * the translated code is the code that runs: the bodies of
    `scriptcrypto.ECDSAVerifyRS` and `ECDSAPubKeyParses`, btcec's `ParsePubKey` and
    `ecdsa.NewSignature` wrappers, secp256k1/v4's `ecdsa.NewSignature`,
    `modNScalarToField` and `makeOrderAsFieldVal`, and the type assumptions of `FieldVal`,
    `ModNScalar`, `JacobianPoint`, `PublicKey` and `ecdsa.Signature` (which
    carry the bodies of their methods, `Signature.Verify` and
    `PublicKey.AsJacobian` among them), as Goose translates them;
  * the field, scalar and group contracts (`SecpArith`, `SecpGroup`);
  * the key parser `secp256k1.ParsePubKey` as `parseSec1` (`ParsePubKeyContract`);
  * no package state: `Signature.Verify` builds `n` as a field value with the
    translated `makeOrderAsFieldVal` (`wpMakeOrderAsFieldVal`), so the former
    assumption that the package variable `ecdsa.orderAsFieldVal` holds it is
    gone;
  * `CurveFacts`, no longer a field: `Point.add` keeps points on the curve,
    and `curveFacts` proves it from `Point.add_onCurve`.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI
open _root_.BtcLean _root_.BtcLean.Secp256k1
open _root_.BtcLean.Btcd.Secp
open github_com.decred.dcrd.dcrec

/-- What the ECDSA verification leaf `ECDSAVerifyRS` is proved from. -/
structure SecpEcdsaHyps [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- `FieldVal`'s type facts and method bodies. -/
  [fieldVal : secp256k1.v4.FieldVal.TypeAssumptions]
  /-- `ModNScalar`'s type facts and method bodies. -/
  [modNScalar : secp256k1.v4.ModNScalar.TypeAssumptions]
  /-- `JacobianPoint`'s type facts and method bodies. -/
  [jacobianPoint : secp256k1.v4.JacobianPoint.TypeAssumptions]
  /-- `PublicKey`'s type facts and method bodies. -/
  [publicKey : secp256k1.v4.PublicKey.TypeAssumptions]
  /-- `ecdsa.Signature`'s type facts and method bodies (`Verify`). -/
  [signature : secp256k1.v4.ecdsa.Signature.TypeAssumptions]
  /-- `scriptcrypto.ECDSAVerifyRS` unfolds to its body. -/
  [verifyRS_unfold : FuncUnfold github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAVerifyRS
    [] github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAVerifyRS.impl]
  /-- `scriptcrypto.ECDSAPubKeyParses` unfolds to its body. -/
  [ecdsaPubKeyParses_unfold : FuncUnfold
    github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAPubKeyParses []
    github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.ECDSAPubKeyParses.impl]
  /-- btcec's `ParsePubKey` unfolds to its body. -/
  [btcecParsePubKey_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.ParsePubKey []
    github_com.btcsuite.btcd.btcec.v2.ParsePubKey.impl]
  /-- btcec's `ecdsa.NewSignature` unfolds to its body. -/
  [btcecNewSignature_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature []
    github_com.btcsuite.btcd.btcec.v2.ecdsa.NewSignature.impl]
  /-- secp256k1/v4's `ecdsa.NewSignature` unfolds to its body. -/
  [newSignature_unfold : FuncUnfold secp256k1.v4.ecdsa.NewSignature []
    secp256k1.v4.ecdsa.NewSignature.impl]
  /-- secp256k1/v4's `inverseFermat` (the fallback of the scalar inverse)
  unfolds to its body. -/
  [inverseFermat_unfold : FuncUnfold secp256k1.v4.inverseFermat []
    secp256k1.v4.inverseFermat.impl]
  /-- secp256k1/v4's `ecdsa.makeOrderAsFieldVal` (`n` as a field value)
  unfolds to its body. -/
  [makeOrderAsFieldVal_unfold : FuncUnfold secp256k1.v4.ecdsa.makeOrderAsFieldVal []
    secp256k1.v4.ecdsa.makeOrderAsFieldVal.impl]
  /-- secp256k1/v4's `ecdsa.modNScalarToField` unfolds to its body. -/
  [modNScalarToField_unfold : FuncUnfold secp256k1.v4.ecdsa.modNScalarToField []
    secp256k1.v4.ecdsa.modNScalarToField.impl]
  /-- The field and scalar operations. -/
  arith : SecpArith GF
  /-- The group operations. -/
  group : SecpGroup GF
  /-- `secp256k1.ParsePubKey` is `parseSec1`. -/
  parsePubKey : ParsePubKeyContract GF

/-- `Point.add` keeps points on the curve: proved in `BtcLean`, not assumed. -/
theorem SecpEcdsaHyps.curve [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (_ : SecpEcdsaHyps GF) : CurveFacts :=
  curveFacts

end TxscriptSecp
end Perennial
