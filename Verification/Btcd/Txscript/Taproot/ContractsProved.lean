import Txscript.Taproot.Contracts

/-!
  # The control-block constants and the leaf-version encoding, from the snapshot

  The snapshot translates the declarations of `taproot.go` that the
  commitment code names (`generate_txscript.py`, `SPEND_PATH_DECLS`): the
  three control-block size constants are untyped integer constants with
  their values, and `TapscriptLeafVersion` is the named `uint8` type, whose
  Lean values are the bytes themselves. The fields of `TaprootVerifyContracts`
  that state them are therefore proved, and `TaprootVerifyContracts.ofSnapshot`
  builds the structure from the fields that remain assumptions:
  `bytes.Compare` and the shape of the two tweak errors.

  Checked claims:
  * `controlBlockBaseSize_eq`, `controlBlockNodeSize_eq`,
    `controlBlockMaxSize_eq`: the three constants are `33`, `32` and `4129`.
  * `val_tapscriptLeafVersion`: a leaf version is the same Go value as the
    byte it is.
  * `TaprootVerifyContracts.ofSnapshot`: the structure, with the constants
    and the identity encoding of leaf versions proved, from `bytes.Compare`
    and the tweak-error shape.
  * `ofSnapshot_leafByte`: in that structure, a leaf version's byte is the
    leaf version itself.
-/

namespace Perennial
open Iris github_com.btcsuite.btcd

namespace TxscriptTaproot

section
variable [GooseExts] [GoGlobalContext]

/-- `ControlBlockBaseSize` is the untyped integer constant `33`. -/
theorem controlBlockBaseSize_eq : txscript.v2.ControlBlockBaseSize = #(33 : Int) := rfl

/-- `ControlBlockNodeSize` is the untyped integer constant `32`. -/
theorem controlBlockNodeSize_eq : txscript.v2.ControlBlockNodeSize = #(32 : Int) := rfl

/-- `ControlBlockMaxSize` is the untyped integer constant `4129`
(`33 + 32 * 128`). -/
theorem controlBlockMaxSize_eq : txscript.v2.ControlBlockMaxSize = #(4129 : Int) := rfl

/-- A leaf version is the same Go value as the byte it is. -/
theorem val_tapscriptLeafVersion (v : txscript.v2.TapscriptLeafVersion) :
    (#v : val) = #(show w8 from v) := rfl

end

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

/-- The hypotheses of the Taproot commitment triples, with the control-block
constants and the leaf-version encoding (the identity on bytes) proved from
the snapshot, given `bytes.Compare`'s contract and the shape of the two tweak
errors. -/
def TaprootVerifyContracts.ofSnapshot (bytesCompare : BytesCompareContract GF)
    (tweakError infinityError : GoInterface)
    (tweakErrorShape : TweakErrorShape tweakError infinityError) :
    TaprootVerifyContracts GF where
  bytesCompare := bytesCompare
  baseSize := controlBlockBaseSize_eq
  nodeSize := controlBlockNodeSize_eq
  maxSize := controlBlockMaxSize_eq
  leafByte v := v
  leafOfByte b := b
  leafByte_leafOfByte _ := rfl
  val_leaf := val_tapscriptLeafVersion
  tweakError := tweakError
  infinityError := infinityError
  tweakErrorShape := tweakErrorShape

/-- In `TaprootVerifyContracts.ofSnapshot`, the byte of a leaf version is the
leaf version itself. -/
theorem ofSnapshot_leafByte (bytesCompare : BytesCompareContract GF)
    (tweakError infinityError : GoInterface)
    (tweakErrorShape : TweakErrorShape tweakError infinityError)
    (v : txscript.v2.TapscriptLeafVersion) :
    (TaprootVerifyContracts.ofSnapshot bytesCompare tweakError infinityError
      tweakErrorShape).leafByte v = v := rfl

end TxscriptTaproot
end Perennial
