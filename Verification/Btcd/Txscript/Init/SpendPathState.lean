import Perennial.Golang.Defn

/-!
  # The values the spend path's package initialisation leaves

  `SpendPathState` names the values that `spendPathInit`
  (`SpendPath.lean`) leaves in the package variables the spend path reads
  and that are not fixed by the program text: the six `errors.New` pointers
  and the three tag slices. Everything else (the order constants, the
  OP_SUCCESS table, the tag bytes) is a fixed value.

  Checked claims: none; this module fixes a structure.
-/

namespace Perennial
namespace TxscriptInit

/-- The pointers and slices the spend path's package initialisation
allocates (module header). -/
structure SpendPathState where
  /-- The `errorString` of `txscript.errECDSAParse`. -/
  ecdsa : Loc
  /-- The `errorString` of `txscript.errSigHashInputIndex`. -/
  inputIndex : Loc
  /-- The `errorString` of `txscript.errInvalidTaprootSigHashType`. -/
  taprootType : Loc
  /-- The `errorString` of `txscript.errSigHashSingleNoOutput`. -/
  single : Loc
  /-- The `errorString` of `scriptcrypto.ErrTapTweakOutOfRange`. -/
  tweak : Loc
  /-- The `errorString` of `scriptcrypto.ErrTapTweakInfinity`. -/
  infinity : Loc
  /-- The slice `chainhash.TagTapSighash` holds. -/
  tagSighash : GoSlice
  /-- The slice `chainhash.TagTapLeaf` holds. -/
  tagLeaf : GoSlice
  /-- The slice `chainhash.TagTapBranch` holds. -/
  tagBranch : GoSlice

end TxscriptInit
end Perennial
