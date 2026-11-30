import Txscript.Taproot.Contracts

/-!
  # Struct points-to instances for `controlBlockFields`

  `parseControlBlockFields` returns a `controlBlockFields` value, and
  `verifyTaprootLeafCommitmentFields` reads its four fields through a
  pointer. A whole-struct points-to needs a `TypedPointsto` instance, and the
  field loads need `AccessStrict` instances; this file states them in the
  form Goose's `proofgen` emits, proved by the tactics it emits (as
  `Txscript/Sighash/Struct.lean` does for the wire structs).

  The `leafVersion` field has the opaque type `TapscriptLeafVersion`, so the
  instances take that type's points-to and its `IntoValTypedUnderlying` as
  instance arguments: these are what the snapshot would provide had it
  translated `taproot.go`, and the theorems of this directory assume them.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace TxscriptTaproot

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [TypedPointsto (GF := GF) txscript.v2.TapscriptLeafVersion]
variable [IntoValTypedUnderlying (GF := GF) txscript.v2.TapscriptLeafVersion
  txscript.v2.TapscriptLeafVersion.underlying]
variable [txscript.v2.controlBlockFields.TypeAssumptions]

/-- Points-to of a `controlBlockFields`: one points-to per field (Goose
`proofgen`). -/
noncomputable instance controlBlockFields_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.controlBlockFields where
  typedPointstoDef l v dq := iprop(
    "internalKey" ∷ typedPointsto
      (structFieldRef txscript.v2.controlBlockFields go!"internalKey" l) v.internalKey' dq ∗
    "outputKeyYIsOdd" ∷ typedPointsto
      (structFieldRef txscript.v2.controlBlockFields go!"outputKeyYIsOdd" l)
      v.outputKeyYIsOdd' dq ∗
    "leafVersion" ∷ typedPointsto
      (structFieldRef txscript.v2.controlBlockFields go!"leafVersion" l) v.leafVersion' dq ∗
    "inclusionProof" ∷ typedPointsto
      (structFieldRef txscript.v2.controlBlockFields go!"inclusionProof" l)
      v.inclusionProof' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `controlBlockFields` value is typed by its underlying struct type
(Goose `proofgen`). -/
noncomputable instance controlBlockFields_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.controlBlockFields
      txscript.v2.controlBlockFields.underlying := by
  solve_into_val_typed_struct

/-- Loading field `internalKey` through a `controlBlockFields` points-to
(Goose `proofgen`). -/
noncomputable instance controlBlockFields_access_load_internalKey (l : Loc)
    (v : txscript.v2.controlBlockFields) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"internalKey" l)
        v.internalKey' dq)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"internalKey" l)
        v.internalKey' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `outputKeyYIsOdd` through a `controlBlockFields` points-to
(Goose `proofgen`). -/
noncomputable instance controlBlockFields_access_load_outputKeyYIsOdd (l : Loc)
    (v : txscript.v2.controlBlockFields) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"outputKeyYIsOdd" l)
        v.outputKeyYIsOdd' dq)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"outputKeyYIsOdd" l)
        v.outputKeyYIsOdd' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `leafVersion` through a `controlBlockFields` points-to
(Goose `proofgen`). -/
noncomputable instance controlBlockFields_access_load_leafVersion (l : Loc)
    (v : txscript.v2.controlBlockFields) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"leafVersion" l)
        v.leafVersion' dq)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"leafVersion" l)
        v.leafVersion' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `inclusionProof` through a `controlBlockFields` points-to
(Goose `proofgen`). -/
noncomputable instance controlBlockFields_access_load_inclusionProof (l : Loc)
    (v : txscript.v2.controlBlockFields) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"inclusionProof" l)
        v.inclusionProof' dq)
      (typedPointsto (structFieldRef txscript.v2.controlBlockFields go!"inclusionProof" l)
        v.inclusionProof' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

end
end TxscriptTaproot
end
end Perennial
