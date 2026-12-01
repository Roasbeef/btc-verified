import Txscript.Init.SigDeps
import Txscript.Engine.Sig.Go.StdErrorsAs
import Txscript.Engine.Sig.Go.StdCheckSignature

/-!
  # The signature dependencies that have no proof

  `SigDeps` (`Engine/Sig/Go/Deps.lean`) has ten fields. Five of its
  statements are proved from translated bodies, `removeSignature` and
  `calcSignatureHash` among them (`DepsProved.lean`), and:

  * `errorsAsScript` is `wpErrorsAsScript` (`StdErrorsAs.lean`, from
    Perennial's translation of `errors`).
  * `errorsAsEcdsa` is `wpErrorsAsEcdsa` once `errECDSAParse` holds an
    `errors.New` value, an interface value of dynamic type
    `*errors.errorString`; such a value is non-nil, which gives
    `ecdsaErr_ne_nil`.
  * `checkSignature` is `wpCheckSignature_of_cache`
    (`StdCheckSignature.lean`), given the contract of the signature cache's
    method (`SigCacheMethodContract`), which the snapshot does not translate.

  `SigDepsResidual` keeps only what has no proof: the pointer inside
  `errECDSAParse`, the values of `binary.LittleEndian` and
  `errSigHashInputIndex`, the package variables holding them
  (`ownSigGlobals`, package initialisation), and `SigCacheMethodContract`.
  `SigDepsResidual.deps` builds the full `SigDeps` from it and the two
  specifications `RemoveSignatureSpec` and `CalcSignatureHashSpec`, which
  are proved (`removeSignatureSpec_of`, `calcSignatureHashSpec_of` in
  `DepsProved.lean`; `ExecHyps.deps` supplies them).

  Checked claims:
  * `errorString_ne_nil`: an `errors.New` value is not the nil interface.
  * `SigDepsResidual.deps`: the full `SigDeps` from the residual fields,
    with `errors.As` and `checkSignature` proved.
  * `SigDepsResidual.deps_ecdsaErr`, `deps_le`, `deps_errIdx`: the built
    structure's values are the residual's.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Sig

/-- An `errors.New` value is not the nil interface. -/
theorem errorString_ne_nil [GooseExts] [GoGlobalContext] (p : Loc) :
    interface.mkOk (go.PointerType errors.errorString.ty) #p ≠ interface.nil := by
  simp [interface.mkOk]

/-- The value `errECDSAParse` holds, an `errors.New` value at pointer `p`. -/
noncomputable abbrev ecdsaErrOf [GooseExts] [GoGlobalContext] (p : Loc) : GoInterface :=
  interface.mkOk (go.PointerType errors.errorString.ty) #p

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- **The signature dependencies with no proof** (module header). -/
structure SigDepsResidual where
  /-- The pointer of the `errors.New` value `errECDSAParse` holds. -/
  ecdsaErrPtr : Loc
  /-- The value of `binary.LittleEndian`. -/
  le : encoding.binary.littleEndian
  /-- The value of `errSigHashInputIndex`. -/
  errIdx : GoInterface
  /-- The package variables hold their values (package initialization). -/
  globals : ⊢ ownSigGlobals GF (ecdsaErrOf ecdsaErrPtr) le errIdx
  /-- The signature cache's method returns what `verifySigCheck` returns. -/
  sigCache : SigCacheMethodContract (GF := GF)

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [errors.errorString.TypeAssumptions]
variable [FuncUnfold errors.asAssign [] errors.asAssign.impl]
variable [FuncUnfold errors.asWalk [] errors.asWalk.impl]
variable [FuncUnfold errors.As [] errors.As.impl]
variable [FuncUnfold txscript.v2.checkSignature [] txscript.v2.checkSignature.impl]

/-- The full `SigDeps` from the residual fields and the `removeSignature` and
`calcSignatureHash` specifications, with `errors.As` and `checkSignature`
proved. -/
noncomputable def SigDepsResidual.deps (R : SigDepsResidual GF) (rs : RemoveSignatureSpec GF)
    (cs : CalcSignatureHashSpec GF) : SigDeps GF where
  ecdsaErr := ecdsaErrOf R.ecdsaErrPtr
  le := R.le
  errIdx := R.errIdx
  ecdsaErr_ne_nil := errorString_ne_nil R.ecdsaErrPtr
  globals := R.globals
  removeSignature := rs
  calcSignatureHash := cs
  errorsAsScript := wpErrorsAsScript
  errorsAsEcdsa := wpErrorsAsEcdsa _ R.ecdsaErrPtr rfl
  checkSignature := wpCheckSignature_of_cache R.sigCache

/-- The built structure's `errECDSAParse` value is the `errors.New` value at
the residual's pointer. -/
theorem SigDepsResidual.deps_ecdsaErr (R : SigDepsResidual GF) (rs : RemoveSignatureSpec GF)
    (cs : CalcSignatureHashSpec GF) :
    (R.deps rs cs).ecdsaErr = ecdsaErrOf R.ecdsaErrPtr := rfl

/-- The built structure's `LittleEndian` value is the residual's. -/
theorem SigDepsResidual.deps_le (R : SigDepsResidual GF) (rs : RemoveSignatureSpec GF)
    (cs : CalcSignatureHashSpec GF) : (R.deps rs cs).le = R.le := rfl

/-- The built structure's `errSigHashInputIndex` value is the residual's. -/
theorem SigDepsResidual.deps_errIdx (R : SigDepsResidual GF) (rs : RemoveSignatureSpec GF)
    (cs : CalcSignatureHashSpec GF) :
    (R.deps rs cs).errIdx = R.errIdx := rfl

end

end Sig
end TxscriptEngine
end Perennial
