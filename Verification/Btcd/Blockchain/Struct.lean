import BlockchainGoose
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Struct points-to instances for the per-input check

  `validateInput` and the view methods it calls read four Go structs through
  pointers: the work item `*txValidateItem`, the view `*UtxoViewpoint`, a
  view entry `*UtxoEntry` and the wrapped transaction `*btcutil.Tx`. This
  file states, for each, the `TypedPointsto` instance, the typing instance
  and the field-load `AccessStrict` instances that Goose's `proofgen`
  generates for it, proved by the tactics `proofgen` emits, and a lemma
  splitting a struct points-to into its fields (`X_fields`).

  `UtxoViewpoint`'s Goose `TypeAssumptions` class names, in its method-set
  fields, types of packages with no Lean model here (`database.DB`,
  `btcutil.Block`), so the generator drops it (`BlockchainGoose/Dropped.txt`).
  `UtxoViewpointFacts` restates its other fields verbatim: the type
  representation, the field accessors, and the `MethodUnfold` facts of
  `LookupEntry` and `FetchPrevOutput`. The two method-set fields are left
  out; no proof here reads a method set (an interface conversion does not).

  Checked claims:
  * `txValidateItem_fields`, `UtxoViewpoint_fields`, `UtxoEntry_fields`,
    `Tx_fields`: a struct points-to is its fields' points-tos.

  The same instances are stated for the goroutine validator `*txValidator`,
  whose methods read its channel and configuration fields.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace github_com.btcsuite.btcd.blockchain

/-- `UtxoViewpoint`'s Goose `TypeAssumptions`, without the two method-set
fields (module header): the type representation, the field accessors and
the bodies of `LookupEntry` and `FetchPrevOutput`. -/
class UtxoViewpointFacts [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] :
    Prop where
  /-- The Lean structure represents the underlying struct type. -/
  type_repr : go.TypeReprUnderlying UtxoViewpoint.underlying UtxoViewpoint
  /-- The named type's underlying type. -/
  underlying : go.UnderlyingDirectedEq UtxoViewpoint.ty UtxoViewpoint.underlying
  /-- Reading field `entries`. -/
  get_entries : ∀ (x : UtxoViewpoint), go.IsGoStepPureDetTagged under
    (StructFieldGet UtxoViewpoint.underlying go!"entries") #x (Val #(x.entries'))
  /-- Writing field `entries`. -/
  set_entries : ∀ (x : UtxoViewpoint) (y : GoMap), go.IsGoStepPureDetTagged under
    (StructFieldSet UtxoViewpoint.underlying go!"entries") (PairV #x #y)
    (Val #(({ x with entries' := y } : UtxoViewpoint)))
  /-- Reading field `bestHash`. -/
  get_bestHash : ∀ (x : UtxoViewpoint), go.IsGoStepPureDetTagged under
    (StructFieldGet UtxoViewpoint.underlying go!"bestHash") #x (Val #(x.bestHash'))
  /-- Writing field `bestHash`. -/
  set_bestHash : ∀ (x : UtxoViewpoint) (y : chainhash.v2.Hash), go.IsGoStepPureDetTagged under
    (StructFieldSet UtxoViewpoint.underlying go!"bestHash") (PairV #x #y)
    (Val #(({ x with bestHash' := y } : UtxoViewpoint)))
  /-- The body of `(*UtxoViewpoint).FetchPrevOutput`. -/
  ptr_FetchPrevOutput_unfold : MethodUnfold (go.GoType.PointerType UtxoViewpoint.ty)
    go!"FetchPrevOutput" UtxoViewpoint.FetchPrevOutput.impl
  /-- The body of `(*UtxoViewpoint).LookupEntry`. -/
  ptr_LookupEntry_unfold : MethodUnfold (go.GoType.PointerType UtxoViewpoint.ty)
    go!"LookupEntry" UtxoViewpoint.LookupEntry.impl

attribute [instance] UtxoViewpointFacts.type_repr UtxoViewpointFacts.underlying
  UtxoViewpointFacts.get_entries UtxoViewpointFacts.set_entries
  UtxoViewpointFacts.get_bestHash UtxoViewpointFacts.set_bestHash
  UtxoViewpointFacts.ptr_FetchPrevOutput_unfold UtxoViewpointFacts.ptr_LookupEntry_unfold

end github_com.btcsuite.btcd.blockchain

namespace BlockchainCheck

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

section txValidateItem
variable [blockchain.txValidateItem.TypeAssumptions]

/-- Points-to of a `txValidateItem`: one points-to per field (Goose `proofgen`). -/
noncomputable instance txValidateItem_typed_pointsto :
    TypedPointsto (GF := GF) blockchain.txValidateItem where
  typedPointstoDef l v dq := iprop(
    "txInIndex" ∷ typedPointsto
      (structFieldRef blockchain.txValidateItem go!"txInIndex" l)
      v.txInIndex' dq ∗
    "txIn" ∷ typedPointsto (structFieldRef blockchain.txValidateItem go!"txIn" l) v.txIn' dq ∗
    "tx" ∷ typedPointsto (structFieldRef blockchain.txValidateItem go!"tx" l) v.tx' dq ∗
    "sigHashes" ∷ typedPointsto
      (structFieldRef blockchain.txValidateItem go!"sigHashes" l)
      v.sigHashes' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `txValidateItem` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance txValidateItem_into_val_typed :
    IntoValTypedUnderlying (GF := GF) blockchain.txValidateItem
      blockchain.txValidateItem.underlying := by
  solve_into_val_typed_struct

/-- Loading field `txInIndex` through a `txValidateItem` points-to (Goose `proofgen`). -/
noncomputable instance txValidateItem_access_load_txInIndex (l : Loc)
    (v : blockchain.txValidateItem)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"txInIndex" l) v.txInIndex' dq)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"txInIndex" l) v.txInIndex' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `txIn` through a `txValidateItem` points-to (Goose `proofgen`). -/
noncomputable instance txValidateItem_access_load_txIn (l : Loc) (v : blockchain.txValidateItem)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"txIn" l) v.txIn' dq)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"txIn" l) v.txIn' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `tx` through a `txValidateItem` points-to (Goose `proofgen`). -/
noncomputable instance txValidateItem_access_load_tx (l : Loc) (v : blockchain.txValidateItem)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"tx" l) v.tx' dq)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"tx" l) v.tx' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `sigHashes` through a `txValidateItem` points-to (Goose `proofgen`). -/
noncomputable instance txValidateItem_access_load_sigHashes (l : Loc)
    (v : blockchain.txValidateItem)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"sigHashes" l) v.sigHashes' dq)
      (typedPointsto (structFieldRef blockchain.txValidateItem go!"sigHashes" l) v.sigHashes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- A `txValidateItem` points-to is its fields' points-tos (at the same fraction). -/
theorem txValidateItem_fields (l : Loc) (v : blockchain.txValidateItem) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef blockchain.txValidateItem go!"txInIndex" l) v.txInIndex' dq ∗
      typedPointsto (structFieldRef blockchain.txValidateItem go!"txIn" l) v.txIn' dq ∗
      typedPointsto (structFieldRef blockchain.txValidateItem go!"tx" l) v.tx' dq ∗
      typedPointsto
        (structFieldRef blockchain.txValidateItem go!"sigHashes" l) v.sigHashes' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, -⟩
  iframe

end txValidateItem

section UtxoViewpoint
variable [blockchain.UtxoViewpointFacts] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [blockchain.UtxoEntry.TypeAssumptions]

/-- Points-to of a `UtxoViewpoint`: one points-to per field (Goose `proofgen`). -/
noncomputable instance UtxoViewpoint_typed_pointsto :
    TypedPointsto (GF := GF) blockchain.UtxoViewpoint where
  typedPointstoDef l v dq := iprop(
    "entries" ∷ typedPointsto
      (structFieldRef blockchain.UtxoViewpoint go!"entries" l)
      v.entries' dq ∗
    "bestHash" ∷ typedPointsto
      (structFieldRef blockchain.UtxoViewpoint go!"bestHash" l)
      v.bestHash' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `UtxoViewpoint` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance UtxoViewpoint_into_val_typed :
    IntoValTypedUnderlying (GF := GF) blockchain.UtxoViewpoint
      blockchain.UtxoViewpoint.underlying := by
  solve_into_val_typed_struct

/-- Loading field `entries` through a `UtxoViewpoint` points-to (Goose `proofgen`). -/
noncomputable instance UtxoViewpoint_access_load_entries (l : Loc) (v : blockchain.UtxoViewpoint)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.UtxoViewpoint go!"entries" l) v.entries' dq)
      (typedPointsto (structFieldRef blockchain.UtxoViewpoint go!"entries" l) v.entries' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `bestHash` through a `UtxoViewpoint` points-to (Goose `proofgen`). -/
noncomputable instance UtxoViewpoint_access_load_bestHash (l : Loc) (v : blockchain.UtxoViewpoint)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.UtxoViewpoint go!"bestHash" l) v.bestHash' dq)
      (typedPointsto (structFieldRef blockchain.UtxoViewpoint go!"bestHash" l) v.bestHash' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- A `UtxoViewpoint` points-to is its fields' points-tos (at the same fraction). -/
theorem UtxoViewpoint_fields (l : Loc) (v : blockchain.UtxoViewpoint) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef blockchain.UtxoViewpoint go!"entries" l) v.entries' dq ∗
      typedPointsto (structFieldRef blockchain.UtxoViewpoint go!"bestHash" l) v.bestHash' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, -⟩, -⟩
  iframe

end UtxoViewpoint

section UtxoEntry
variable [blockchain.txoFlags.TypeAssumptions] [blockchain.UtxoEntry.TypeAssumptions]

/-- Points-to of a `UtxoEntry`: one points-to per field (Goose `proofgen`). -/
noncomputable instance UtxoEntry_typed_pointsto :
    TypedPointsto (GF := GF) blockchain.UtxoEntry where
  typedPointstoDef l v dq := iprop(
    "amount" ∷ typedPointsto (structFieldRef blockchain.UtxoEntry go!"amount" l) v.amount' dq ∗
    "pkScript" ∷ typedPointsto
      (structFieldRef blockchain.UtxoEntry go!"pkScript" l)
      v.pkScript' dq ∗
    "blockHeight" ∷ typedPointsto
      (structFieldRef blockchain.UtxoEntry go!"blockHeight" l)
      v.blockHeight' dq ∗
    "packedFlags" ∷ typedPointsto
      (structFieldRef blockchain.UtxoEntry go!"packedFlags" l)
      v.packedFlags' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `UtxoEntry` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance UtxoEntry_into_val_typed :
    IntoValTypedUnderlying (GF := GF) blockchain.UtxoEntry
      blockchain.UtxoEntry.underlying := by
  solve_into_val_typed_struct

/-- Loading field `amount` through a `UtxoEntry` points-to (Goose `proofgen`). -/
noncomputable instance UtxoEntry_access_load_amount (l : Loc) (v : blockchain.UtxoEntry)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"amount" l) v.amount' dq)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"amount" l) v.amount' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `pkScript` through a `UtxoEntry` points-to (Goose `proofgen`). -/
noncomputable instance UtxoEntry_access_load_pkScript (l : Loc) (v : blockchain.UtxoEntry)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"pkScript" l) v.pkScript' dq)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"pkScript" l) v.pkScript' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `blockHeight` through a `UtxoEntry` points-to (Goose `proofgen`). -/
noncomputable instance UtxoEntry_access_load_blockHeight (l : Loc) (v : blockchain.UtxoEntry)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"blockHeight" l) v.blockHeight' dq)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"blockHeight" l) v.blockHeight' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `packedFlags` through a `UtxoEntry` points-to (Goose `proofgen`). -/
noncomputable instance UtxoEntry_access_load_packedFlags (l : Loc) (v : blockchain.UtxoEntry)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"packedFlags" l) v.packedFlags' dq)
      (typedPointsto (structFieldRef blockchain.UtxoEntry go!"packedFlags" l) v.packedFlags' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- A `UtxoEntry` points-to is its fields' points-tos (at the same fraction). -/
theorem UtxoEntry_fields (l : Loc) (v : blockchain.UtxoEntry) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef blockchain.UtxoEntry go!"amount" l) v.amount' dq ∗
      typedPointsto (structFieldRef blockchain.UtxoEntry go!"pkScript" l) v.pkScript' dq ∗
      typedPointsto (structFieldRef blockchain.UtxoEntry go!"blockHeight" l) v.blockHeight' dq ∗
      typedPointsto (structFieldRef blockchain.UtxoEntry go!"packedFlags" l) v.packedFlags' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, -⟩
  iframe

end UtxoEntry

section Tx
variable [btcutil.v2.Tx.TypeAssumptions]

/-- Points-to of a `Tx`: one points-to per field (Goose `proofgen`). -/
noncomputable instance Tx_typed_pointsto :
    TypedPointsto (GF := GF) btcutil.v2.Tx where
  typedPointstoDef l v dq := iprop(
    "msgTx" ∷ typedPointsto (structFieldRef btcutil.v2.Tx go!"msgTx" l) v.msgTx' dq ∗
    "txHash" ∷ typedPointsto (structFieldRef btcutil.v2.Tx go!"txHash" l) v.txHash' dq ∗
    "txHashWitness" ∷ typedPointsto
      (structFieldRef btcutil.v2.Tx go!"txHashWitness" l)
      v.txHashWitness' dq ∗
    "txHasWitness" ∷ typedPointsto
      (structFieldRef btcutil.v2.Tx go!"txHasWitness" l)
      v.txHasWitness' dq ∗
    "txIndex" ∷ typedPointsto (structFieldRef btcutil.v2.Tx go!"txIndex" l) v.txIndex' dq ∗
    "rawBytes" ∷ typedPointsto (structFieldRef btcutil.v2.Tx go!"rawBytes" l) v.rawBytes' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `Tx` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance Tx_into_val_typed :
    IntoValTypedUnderlying (GF := GF) btcutil.v2.Tx
      btcutil.v2.Tx.underlying := by
  solve_into_val_typed_struct

/-- Loading field `msgTx` through a `Tx` points-to (Goose `proofgen`). -/
noncomputable instance Tx_access_load_msgTx (l : Loc) (v : btcutil.v2.Tx)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"msgTx" l) v.msgTx' dq)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"msgTx" l) v.msgTx' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `txHash` through a `Tx` points-to (Goose `proofgen`). -/
noncomputable instance Tx_access_load_txHash (l : Loc) (v : btcutil.v2.Tx)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txHash" l) v.txHash' dq)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txHash" l) v.txHash' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `txHashWitness` through a `Tx` points-to (Goose `proofgen`). -/
noncomputable instance Tx_access_load_txHashWitness (l : Loc) (v : btcutil.v2.Tx)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txHashWitness" l) v.txHashWitness' dq)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txHashWitness" l) v.txHashWitness' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `txHasWitness` through a `Tx` points-to (Goose `proofgen`). -/
noncomputable instance Tx_access_load_txHasWitness (l : Loc) (v : btcutil.v2.Tx)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txHasWitness" l) v.txHasWitness' dq)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txHasWitness" l) v.txHasWitness' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `txIndex` through a `Tx` points-to (Goose `proofgen`). -/
noncomputable instance Tx_access_load_txIndex (l : Loc) (v : btcutil.v2.Tx)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txIndex" l) v.txIndex' dq)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"txIndex" l) v.txIndex' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `rawBytes` through a `Tx` points-to (Goose `proofgen`). -/
noncomputable instance Tx_access_load_rawBytes (l : Loc) (v : btcutil.v2.Tx)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"rawBytes" l) v.rawBytes' dq)
      (typedPointsto (structFieldRef btcutil.v2.Tx go!"rawBytes" l) v.rawBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- A `Tx` points-to is its fields' points-tos (at the same fraction). -/
theorem Tx_fields (l : Loc) (v : btcutil.v2.Tx) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef btcutil.v2.Tx go!"msgTx" l) v.msgTx' dq ∗
      typedPointsto (structFieldRef btcutil.v2.Tx go!"txHash" l) v.txHash' dq ∗
      typedPointsto (structFieldRef btcutil.v2.Tx go!"txHashWitness" l) v.txHashWitness' dq ∗
      typedPointsto (structFieldRef btcutil.v2.Tx go!"txHasWitness" l) v.txHasWitness' dq ∗
      typedPointsto (structFieldRef btcutil.v2.Tx go!"txIndex" l) v.txIndex' dq ∗
      typedPointsto (structFieldRef btcutil.v2.Tx go!"rawBytes" l) v.rawBytes' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, H5, -⟩, -⟩
  iframe

end Tx

section txValidator
variable [blockchain.txValidator.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]

/-- Points-to of a `txValidator`: one points-to per field (Goose `proofgen`). -/
noncomputable instance txValidator_typed_pointsto :
    TypedPointsto (GF := GF) blockchain.txValidator where
  typedPointstoDef l v dq := iprop(
    "validateChan" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"validateChan" l) v.validateChan' dq ∗
    "quitChan" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"quitChan" l) v.quitChan' dq ∗
    "resultChan" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"resultChan" l) v.resultChan' dq ∗
    "utxoView" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"utxoView" l) v.utxoView' dq ∗
    "flags" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"flags" l) v.flags' dq ∗
    "sigCache" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"sigCache" l) v.sigCache' dq ∗
    "hashCache" ∷ typedPointsto (structFieldRef blockchain.txValidator go!"hashCache" l) v.hashCache' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `txValidator` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance txValidator_into_val_typed :
    IntoValTypedUnderlying (GF := GF) blockchain.txValidator
      blockchain.txValidator.underlying := by
  solve_into_val_typed_struct

/-- Loading field `validateChan` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_validateChan (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"validateChan" l) v.validateChan' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"validateChan" l) v.validateChan' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `quitChan` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_quitChan (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"quitChan" l) v.quitChan' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"quitChan" l) v.quitChan' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `resultChan` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_resultChan (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"resultChan" l) v.resultChan' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"resultChan" l) v.resultChan' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `utxoView` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_utxoView (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"utxoView" l) v.utxoView' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"utxoView" l) v.utxoView' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `flags` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_flags (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"flags" l) v.flags' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"flags" l) v.flags' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `sigCache` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_sigCache (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"sigCache" l) v.sigCache' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"sigCache" l) v.sigCache' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading field `hashCache` through a `txValidator` points-to (Goose `proofgen`). -/
noncomputable instance txValidator_access_load_hashCache (l : Loc) (v : blockchain.txValidator)
    (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef blockchain.txValidator go!"hashCache" l) v.hashCache' dq)
      (typedPointsto (structFieldRef blockchain.txValidator go!"hashCache" l) v.hashCache' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

end txValidator

end

end BlockchainCheck
end
end Perennial
