import Txscript.Init.SigDeps
import Txscript.Engine.Sig.Go.StdErrorsAs
import Txscript.Engine.Sig.Go.StdCheckSignature

/-!
  # The signature dependencies that have no proof

  `SigDeps` (`Engine/Sig/Go/Deps.lean`) has ten fields. Three of its
  statements are proved from translated bodies:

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
  (`ownSigGlobals`, package initialisation), the `removeSignature` and
  `calcSignatureHash` statements (see below), and `SigCacheMethodContract`.
  `SigDepsResidual.deps` builds the full `SigDeps`.

  `removeSignature` and `calcSignatureHash` stay: their proved triples
  (`wpRemoveSignatureRO`, `wpCalcSignatureHashRO` in `DepsProved.lean`) hold
  under a signature length bound, a script code that tokenizes with fewer
  than `2 ^ 31` bytes, and the opcode table, which the unconditional fields
  do not carry, and the legacy handlers that consume the fields do not
  establish those conditions.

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
  /-- `removeSignature(script, sig)` returns the script with every push of
  the signature removed, read-only, and whether anything was removed
  (`SigDeps.removeSignature`). -/
  removeSignature : ∀ (sub sig : GoSlice) (code s : List w8),
    {{ (sub ↦*□ code ∗ sig ↦*□ s : IProp GF) }}
      (App (App (Val #(functions txscript.v2.removeSignature [])) (Val #sub)) (Val #sig))
    {{ (r : GoSlice) (m : Bool), RET (PairV #r #m);
        r ↦*□ ofU8 (Sig.removeSignature (toU8 code) (toU8 s)).1 ∗
        ⌜m = (Sig.removeSignature (toU8 code) (toU8 s)).2⌝ }}
  /-- `calcSignatureHash(script, hashType, tx, idx)`, for an index naming an
  input of the represented transaction, returns the legacy sighash
  (`SigDeps.calcSignatureHash`). -/
  calcSignatureHash : ∀ (sub : GoSlice) (code : List w8) (ht : w32) (txl : Loc)
    (tx : _root_.BtcLean.Tx) (idx : w64),
    0 ≤ sint.Z idx → (sint.Z idx).toNat < tx.body.inputs.val.length →
    {{ (sub ↦*□ code ∗ TxscriptSighash.ownMsgTx txl tx : IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash [])) (Val #sub))
        (Val #ht)) (Val #txl)) (Val #idx))
    {{ (h : GoSlice), RET #h; h ↦*□ ofU8 (_root_.BtcLean.Script.Sighash.legacy (toU8 code) tx
        (sint.Z idx).toNat (UInt32.ofBitVec ht)).bytes }}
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

/-- The full `SigDeps` from the residual fields, with `errors.As` and
`checkSignature` proved. -/
noncomputable def SigDepsResidual.deps (R : SigDepsResidual GF) : SigDeps GF where
  ecdsaErr := ecdsaErrOf R.ecdsaErrPtr
  le := R.le
  errIdx := R.errIdx
  ecdsaErr_ne_nil := errorString_ne_nil R.ecdsaErrPtr
  globals := R.globals
  removeSignature := R.removeSignature
  calcSignatureHash := R.calcSignatureHash
  errorsAsScript := wpErrorsAsScript
  errorsAsEcdsa := wpErrorsAsEcdsa _ R.ecdsaErrPtr rfl
  checkSignature := wpCheckSignature_of_cache R.sigCache

/-- The built structure's `errECDSAParse` value is the `errors.New` value at
the residual's pointer. -/
theorem SigDepsResidual.deps_ecdsaErr (R : SigDepsResidual GF) :
    R.deps.ecdsaErr = ecdsaErrOf R.ecdsaErrPtr := rfl

/-- The built structure's `LittleEndian` value is the residual's. -/
theorem SigDepsResidual.deps_le (R : SigDepsResidual GF) : R.deps.le = R.le := rfl

/-- The built structure's `errSigHashInputIndex` value is the residual's. -/
theorem SigDepsResidual.deps_errIdx (R : SigDepsResidual GF) : R.deps.errIdx = R.errIdx := rfl

end

end Sig
end TxscriptEngine
end Perennial
