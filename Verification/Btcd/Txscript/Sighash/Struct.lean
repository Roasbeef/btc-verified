import TxscriptGoose
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Struct points-to instances for the sighash proofs

  The sighash code reads Go structs through pointers: `*wire.MsgTx`,
  `*wire.TxIn`, `*wire.TxOut`, `wire.OutPoint`, the hash cache
  `*TxSigHashes` with its two embedded midstates, the taproot options
  `*taprootSigHashOptions`, and the standard library's `bytes.Buffer`. A
  whole-struct points-to needs a `TypedPointsto` instance, and field loads
  and stores through it need `AccessStrict` instances. Goose's `proofgen`
  generates exactly these; this file states them in the same form, for the
  structs the sighash proofs use (Perennial's own `bytes.Buffer` and
  `binary.littleEndian` instances live in `GeneratedProof/bytes` and
  `GeneratedProof/encoding/binary`, which are not built in the shared package
  directory). Each instance is proved by the tactics `proofgen` emits, so
  nothing here is assumed beyond the snapshot's per-type `TypeAssumptions`.

  A struct points-to is, by definition, one points-to per field, so a proof
  may split a struct into its fields (`X_fields`, for each struct `X`).
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace TxscriptSighash

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

section littleEndian
variable [encoding.binary.littleEndian.TypeAssumptions]

/-- Points-to of a `littleEndian`: one points-to per field (Goose `proofgen`). -/
noncomputable instance littleEndian_typed_pointsto :
    TypedPointsto (GF := GF) encoding.binary.littleEndian where
  typedPointstoDef l v dq := iprop(
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `littleEndian` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance littleEndian_into_val_typed :
    IntoValTypedUnderlying (GF := GF) encoding.binary.littleEndian encoding.binary.littleEndian.underlying := by
  solve_into_val_typed_struct

end littleEndian

section Buffer
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]

/-- Points-to of a `Buffer`: one points-to per field (Goose `proofgen`). -/
noncomputable instance Buffer_typed_pointsto :
    TypedPointsto (GF := GF) bytes.Buffer where
  typedPointstoDef l v dq := iprop(
    "buf" ∷ typedPointsto (structFieldRef bytes.Buffer go!"buf" l) v.buf' dq ∗
    "off" ∷ typedPointsto (structFieldRef bytes.Buffer go!"off" l) v.off' dq ∗
    "lastRead" ∷ typedPointsto (structFieldRef bytes.Buffer go!"lastRead" l) v.lastRead' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `Buffer` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance Buffer_into_val_typed :
    IntoValTypedUnderlying (GF := GF) bytes.Buffer bytes.Buffer.underlying := by
  solve_into_val_typed_struct

/-- Loading field `buf` through a `Buffer` points-to (Goose `proofgen`). -/
noncomputable instance Buffer_access_load_buf (l : Loc) (v : bytes.Buffer) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef bytes.Buffer go!"buf" l) v.buf' dq)
      (typedPointsto (structFieldRef bytes.Buffer go!"buf" l) v.buf' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `buf` through a `Buffer` points-to (Goose `proofgen`). -/
noncomputable instance Buffer_access_store_buf (l : Loc) (v : bytes.Buffer) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef bytes.Buffer go!"buf" l) v.buf' (DFrac.own 1))
      (typedPointsto (structFieldRef bytes.Buffer go!"buf" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with buf' := y } : bytes.Buffer) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `off` through a `Buffer` points-to (Goose `proofgen`). -/
noncomputable instance Buffer_access_load_off (l : Loc) (v : bytes.Buffer) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef bytes.Buffer go!"off" l) v.off' dq)
      (typedPointsto (structFieldRef bytes.Buffer go!"off" l) v.off' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `off` through a `Buffer` points-to (Goose `proofgen`). -/
noncomputable instance Buffer_access_store_off (l : Loc) (v : bytes.Buffer) (y : w64) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef bytes.Buffer go!"off" l) v.off' (DFrac.own 1))
      (typedPointsto (structFieldRef bytes.Buffer go!"off" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with off' := y } : bytes.Buffer) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `lastRead` through a `Buffer` points-to (Goose `proofgen`). -/
noncomputable instance Buffer_access_load_lastRead (l : Loc) (v : bytes.Buffer) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef bytes.Buffer go!"lastRead" l) v.lastRead' dq)
      (typedPointsto (structFieldRef bytes.Buffer go!"lastRead" l) v.lastRead' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `lastRead` through a `Buffer` points-to (Goose `proofgen`). -/
noncomputable instance Buffer_access_store_lastRead (l : Loc) (v : bytes.Buffer) (y : bytes.readOp) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef bytes.Buffer go!"lastRead" l) v.lastRead' (DFrac.own 1))
      (typedPointsto (structFieldRef bytes.Buffer go!"lastRead" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with lastRead' := y } : bytes.Buffer) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `Buffer` points-to is its fields' points-tos (at the same fraction). -/
theorem Buffer_fields (l : Loc) (v : bytes.Buffer) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef bytes.Buffer go!"buf" l) v.buf' dq ∗
      typedPointsto (structFieldRef bytes.Buffer go!"off" l) v.off' dq ∗
      typedPointsto (structFieldRef bytes.Buffer go!"lastRead" l) v.lastRead' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, -⟩, -⟩
  iframe

end Buffer

section OutPoint
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]

/-- Points-to of a `OutPoint`: one points-to per field (Goose `proofgen`). -/
noncomputable instance OutPoint_typed_pointsto :
    TypedPointsto (GF := GF) wire.v2.OutPoint where
  typedPointstoDef l v dq := iprop(
    "Hash" ∷ typedPointsto (structFieldRef wire.v2.OutPoint go!"Hash" l) v.Hash' dq ∗
    "Index" ∷ typedPointsto (structFieldRef wire.v2.OutPoint go!"Index" l) v.Index' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `OutPoint` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance OutPoint_into_val_typed :
    IntoValTypedUnderlying (GF := GF) wire.v2.OutPoint wire.v2.OutPoint.underlying := by
  solve_into_val_typed_struct

/-- Loading field `Hash` through a `OutPoint` points-to (Goose `proofgen`). -/
noncomputable instance OutPoint_access_load_Hash (l : Loc) (v : wire.v2.OutPoint) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Hash" l) v.Hash' dq)
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Hash" l) v.Hash' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `Hash` through a `OutPoint` points-to (Goose `proofgen`). -/
noncomputable instance OutPoint_access_store_Hash (l : Loc) (v : wire.v2.OutPoint) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Hash" l) v.Hash' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Hash" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with Hash' := y } : wire.v2.OutPoint) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `Index` through a `OutPoint` points-to (Goose `proofgen`). -/
noncomputable instance OutPoint_access_load_Index (l : Loc) (v : wire.v2.OutPoint) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Index" l) v.Index' dq)
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Index" l) v.Index' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `Index` through a `OutPoint` points-to (Goose `proofgen`). -/
noncomputable instance OutPoint_access_store_Index (l : Loc) (v : wire.v2.OutPoint) (y : w32) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Index" l) v.Index' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.OutPoint go!"Index" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with Index' := y } : wire.v2.OutPoint) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `OutPoint` points-to is its fields' points-tos (at the same fraction). -/
theorem OutPoint_fields (l : Loc) (v : wire.v2.OutPoint) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef wire.v2.OutPoint go!"Hash" l) v.Hash' dq ∗
      typedPointsto (structFieldRef wire.v2.OutPoint go!"Index" l) v.Index' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, -⟩, -⟩
  iframe

end OutPoint

section TxIn
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]

/-- Points-to of a `TxIn`: one points-to per field (Goose `proofgen`). -/
noncomputable instance TxIn_typed_pointsto :
    TypedPointsto (GF := GF) wire.v2.TxIn where
  typedPointstoDef l v dq := iprop(
    "PreviousOutPoint" ∷ typedPointsto (structFieldRef wire.v2.TxIn go!"PreviousOutPoint" l) v.PreviousOutPoint' dq ∗
    "SignatureScript" ∷ typedPointsto (structFieldRef wire.v2.TxIn go!"SignatureScript" l) v.SignatureScript' dq ∗
    "Witness" ∷ typedPointsto (structFieldRef wire.v2.TxIn go!"Witness" l) v.Witness' dq ∗
    "Sequence" ∷ typedPointsto (structFieldRef wire.v2.TxIn go!"Sequence" l) v.Sequence' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `TxIn` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance TxIn_into_val_typed :
    IntoValTypedUnderlying (GF := GF) wire.v2.TxIn wire.v2.TxIn.underlying := by
  solve_into_val_typed_struct

/-- Loading field `PreviousOutPoint` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_load_PreviousOutPoint (l : Loc) (v : wire.v2.TxIn) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"PreviousOutPoint" l) v.PreviousOutPoint' dq)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"PreviousOutPoint" l) v.PreviousOutPoint' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `PreviousOutPoint` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_store_PreviousOutPoint (l : Loc) (v : wire.v2.TxIn) (y : wire.v2.OutPoint) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"PreviousOutPoint" l) v.PreviousOutPoint' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.TxIn go!"PreviousOutPoint" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with PreviousOutPoint' := y } : wire.v2.TxIn) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `SignatureScript` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_load_SignatureScript (l : Loc) (v : wire.v2.TxIn) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"SignatureScript" l) v.SignatureScript' dq)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"SignatureScript" l) v.SignatureScript' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `SignatureScript` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_store_SignatureScript (l : Loc) (v : wire.v2.TxIn) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"SignatureScript" l) v.SignatureScript' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.TxIn go!"SignatureScript" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with SignatureScript' := y } : wire.v2.TxIn) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `Witness` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_load_Witness (l : Loc) (v : wire.v2.TxIn) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Witness" l) v.Witness' dq)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Witness" l) v.Witness' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `Witness` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_store_Witness (l : Loc) (v : wire.v2.TxIn) (y : wire.v2.TxWitness) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Witness" l) v.Witness' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Witness" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with Witness' := y } : wire.v2.TxIn) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `Sequence` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_load_Sequence (l : Loc) (v : wire.v2.TxIn) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Sequence" l) v.Sequence' dq)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Sequence" l) v.Sequence' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `Sequence` through a `TxIn` points-to (Goose `proofgen`). -/
noncomputable instance TxIn_access_store_Sequence (l : Loc) (v : wire.v2.TxIn) (y : w32) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Sequence" l) v.Sequence' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.TxIn go!"Sequence" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with Sequence' := y } : wire.v2.TxIn) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `TxIn` points-to is its fields' points-tos (at the same fraction). -/
theorem TxIn_fields (l : Loc) (v : wire.v2.TxIn) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef wire.v2.TxIn go!"PreviousOutPoint" l) v.PreviousOutPoint' dq ∗
      typedPointsto (structFieldRef wire.v2.TxIn go!"SignatureScript" l) v.SignatureScript' dq ∗
      typedPointsto (structFieldRef wire.v2.TxIn go!"Witness" l) v.Witness' dq ∗
      typedPointsto (structFieldRef wire.v2.TxIn go!"Sequence" l) v.Sequence' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, -⟩
  iframe

end TxIn

section TxOut
variable [wire.v2.TxOut.TypeAssumptions]

/-- Points-to of a `TxOut`: one points-to per field (Goose `proofgen`). -/
noncomputable instance TxOut_typed_pointsto :
    TypedPointsto (GF := GF) wire.v2.TxOut where
  typedPointstoDef l v dq := iprop(
    "Value" ∷ typedPointsto (structFieldRef wire.v2.TxOut go!"Value" l) v.Value' dq ∗
    "PkScript" ∷ typedPointsto (structFieldRef wire.v2.TxOut go!"PkScript" l) v.PkScript' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `TxOut` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance TxOut_into_val_typed :
    IntoValTypedUnderlying (GF := GF) wire.v2.TxOut wire.v2.TxOut.underlying := by
  solve_into_val_typed_struct

/-- Loading field `Value` through a `TxOut` points-to (Goose `proofgen`). -/
noncomputable instance TxOut_access_load_Value (l : Loc) (v : wire.v2.TxOut) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxOut go!"Value" l) v.Value' dq)
      (typedPointsto (structFieldRef wire.v2.TxOut go!"Value" l) v.Value' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `Value` through a `TxOut` points-to (Goose `proofgen`). -/
noncomputable instance TxOut_access_store_Value (l : Loc) (v : wire.v2.TxOut) (y : w64) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxOut go!"Value" l) v.Value' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.TxOut go!"Value" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with Value' := y } : wire.v2.TxOut) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `PkScript` through a `TxOut` points-to (Goose `proofgen`). -/
noncomputable instance TxOut_access_load_PkScript (l : Loc) (v : wire.v2.TxOut) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxOut go!"PkScript" l) v.PkScript' dq)
      (typedPointsto (structFieldRef wire.v2.TxOut go!"PkScript" l) v.PkScript' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `PkScript` through a `TxOut` points-to (Goose `proofgen`). -/
noncomputable instance TxOut_access_store_PkScript (l : Loc) (v : wire.v2.TxOut) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.TxOut go!"PkScript" l) v.PkScript' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.TxOut go!"PkScript" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with PkScript' := y } : wire.v2.TxOut) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `TxOut` points-to is its fields' points-tos (at the same fraction). -/
theorem TxOut_fields (l : Loc) (v : wire.v2.TxOut) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef wire.v2.TxOut go!"Value" l) v.Value' dq ∗
      typedPointsto (structFieldRef wire.v2.TxOut go!"PkScript" l) v.PkScript' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, -⟩, -⟩
  iframe

end TxOut

section MsgTx
variable [wire.v2.MsgTx.TypeAssumptions]

/-- Points-to of a `MsgTx`: one points-to per field (Goose `proofgen`). -/
noncomputable instance MsgTx_typed_pointsto :
    TypedPointsto (GF := GF) wire.v2.MsgTx where
  typedPointstoDef l v dq := iprop(
    "Version" ∷ typedPointsto (structFieldRef wire.v2.MsgTx go!"Version" l) v.Version' dq ∗
    "TxIn" ∷ typedPointsto (structFieldRef wire.v2.MsgTx go!"TxIn" l) v.TxIn' dq ∗
    "TxOut" ∷ typedPointsto (structFieldRef wire.v2.MsgTx go!"TxOut" l) v.TxOut' dq ∗
    "LockTime" ∷ typedPointsto (structFieldRef wire.v2.MsgTx go!"LockTime" l) v.LockTime' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `MsgTx` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance MsgTx_into_val_typed :
    IntoValTypedUnderlying (GF := GF) wire.v2.MsgTx wire.v2.MsgTx.underlying := by
  solve_into_val_typed_struct

/-- Loading field `Version` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_load_Version (l : Loc) (v : wire.v2.MsgTx) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"Version" l) v.Version' dq)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"Version" l) v.Version' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `Version` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_store_Version (l : Loc) (v : wire.v2.MsgTx) (y : w32) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"Version" l) v.Version' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"Version" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with Version' := y } : wire.v2.MsgTx) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `TxIn` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_load_TxIn (l : Loc) (v : wire.v2.MsgTx) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxIn" l) v.TxIn' dq)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxIn" l) v.TxIn' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `TxIn` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_store_TxIn (l : Loc) (v : wire.v2.MsgTx) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxIn" l) v.TxIn' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxIn" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with TxIn' := y } : wire.v2.MsgTx) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `TxOut` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_load_TxOut (l : Loc) (v : wire.v2.MsgTx) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxOut" l) v.TxOut' dq)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxOut" l) v.TxOut' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `TxOut` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_store_TxOut (l : Loc) (v : wire.v2.MsgTx) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxOut" l) v.TxOut' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"TxOut" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with TxOut' := y } : wire.v2.MsgTx) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `LockTime` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_load_LockTime (l : Loc) (v : wire.v2.MsgTx) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"LockTime" l) v.LockTime' dq)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"LockTime" l) v.LockTime' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `LockTime` through a `MsgTx` points-to (Goose `proofgen`). -/
noncomputable instance MsgTx_access_store_LockTime (l : Loc) (v : wire.v2.MsgTx) (y : w32) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"LockTime" l) v.LockTime' (DFrac.own 1))
      (typedPointsto (structFieldRef wire.v2.MsgTx go!"LockTime" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with LockTime' := y } : wire.v2.MsgTx) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `MsgTx` points-to is its fields' points-tos (at the same fraction). -/
theorem MsgTx_fields (l : Loc) (v : wire.v2.MsgTx) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef wire.v2.MsgTx go!"Version" l) v.Version' dq ∗
      typedPointsto (structFieldRef wire.v2.MsgTx go!"TxIn" l) v.TxIn' dq ∗
      typedPointsto (structFieldRef wire.v2.MsgTx go!"TxOut" l) v.TxOut' dq ∗
      typedPointsto (structFieldRef wire.v2.MsgTx go!"LockTime" l) v.LockTime' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, -⟩
  iframe

end MsgTx

section SegwitSigHashMidstate
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]

/-- Points-to of a `SegwitSigHashMidstate`: one points-to per field (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.SegwitSigHashMidstate where
  typedPointstoDef l v dq := iprop(
    "HashPrevOutsV0" ∷ typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l) v.HashPrevOutsV0' dq ∗
    "HashSequenceV0" ∷ typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l) v.HashSequenceV0' dq ∗
    "HashOutputsV0" ∷ typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l) v.HashOutputsV0' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `SegwitSigHashMidstate` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.SegwitSigHashMidstate txscript.v2.SegwitSigHashMidstate.underlying := by
  solve_into_val_typed_struct

/-- Loading field `HashPrevOutsV0` through a `SegwitSigHashMidstate` points-to (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_access_load_HashPrevOutsV0 (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l) v.HashPrevOutsV0' dq)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l) v.HashPrevOutsV0' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashPrevOutsV0` through a `SegwitSigHashMidstate` points-to (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_access_store_HashPrevOutsV0 (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l) v.HashPrevOutsV0' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashPrevOutsV0' := y } : txscript.v2.SegwitSigHashMidstate) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `HashSequenceV0` through a `SegwitSigHashMidstate` points-to (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_access_load_HashSequenceV0 (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l) v.HashSequenceV0' dq)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l) v.HashSequenceV0' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashSequenceV0` through a `SegwitSigHashMidstate` points-to (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_access_store_HashSequenceV0 (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l) v.HashSequenceV0' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashSequenceV0' := y } : txscript.v2.SegwitSigHashMidstate) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `HashOutputsV0` through a `SegwitSigHashMidstate` points-to (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_access_load_HashOutputsV0 (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l) v.HashOutputsV0' dq)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l) v.HashOutputsV0' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashOutputsV0` through a `SegwitSigHashMidstate` points-to (Goose `proofgen`). -/
noncomputable instance SegwitSigHashMidstate_access_store_HashOutputsV0 (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l) v.HashOutputsV0' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashOutputsV0' := y } : txscript.v2.SegwitSigHashMidstate) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `SegwitSigHashMidstate` points-to is its fields' points-tos (at the same fraction). -/
theorem SegwitSigHashMidstate_fields (l : Loc) (v : txscript.v2.SegwitSigHashMidstate) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashPrevOutsV0" l) v.HashPrevOutsV0' dq ∗
      typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashSequenceV0" l) v.HashSequenceV0' dq ∗
      typedPointsto (structFieldRef txscript.v2.SegwitSigHashMidstate go!"HashOutputsV0" l) v.HashOutputsV0' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, -⟩, -⟩
  iframe

end SegwitSigHashMidstate

section TaprootSigHashMidState
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]

/-- Points-to of a `TaprootSigHashMidState`: one points-to per field (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.TaprootSigHashMidState where
  typedPointstoDef l v dq := iprop(
    "HashPrevOutsV1" ∷ typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l) v.HashPrevOutsV1' dq ∗
    "HashSequenceV1" ∷ typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l) v.HashSequenceV1' dq ∗
    "HashOutputsV1" ∷ typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l) v.HashOutputsV1' dq ∗
    "HashInputScriptsV1" ∷ typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l) v.HashInputScriptsV1' dq ∗
    "HashInputAmountsV1" ∷ typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l) v.HashInputAmountsV1' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `TaprootSigHashMidState` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.TaprootSigHashMidState txscript.v2.TaprootSigHashMidState.underlying := by
  solve_into_val_typed_struct

/-- Loading field `HashPrevOutsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_load_HashPrevOutsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l) v.HashPrevOutsV1' dq)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l) v.HashPrevOutsV1' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashPrevOutsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_store_HashPrevOutsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l) v.HashPrevOutsV1' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashPrevOutsV1' := y } : txscript.v2.TaprootSigHashMidState) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `HashSequenceV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_load_HashSequenceV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l) v.HashSequenceV1' dq)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l) v.HashSequenceV1' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashSequenceV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_store_HashSequenceV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l) v.HashSequenceV1' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashSequenceV1' := y } : txscript.v2.TaprootSigHashMidState) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `HashOutputsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_load_HashOutputsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l) v.HashOutputsV1' dq)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l) v.HashOutputsV1' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashOutputsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_store_HashOutputsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l) v.HashOutputsV1' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashOutputsV1' := y } : txscript.v2.TaprootSigHashMidState) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `HashInputScriptsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_load_HashInputScriptsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l) v.HashInputScriptsV1' dq)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l) v.HashInputScriptsV1' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashInputScriptsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_store_HashInputScriptsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l) v.HashInputScriptsV1' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashInputScriptsV1' := y } : txscript.v2.TaprootSigHashMidState) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `HashInputAmountsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_load_HashInputAmountsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l) v.HashInputAmountsV1' dq)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l) v.HashInputAmountsV1' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `HashInputAmountsV1` through a `TaprootSigHashMidState` points-to (Goose `proofgen`). -/
noncomputable instance TaprootSigHashMidState_access_store_HashInputAmountsV1 (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (y : chainhash.v2.Hash) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l) v.HashInputAmountsV1' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with HashInputAmountsV1' := y } : txscript.v2.TaprootSigHashMidState) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `TaprootSigHashMidState` points-to is its fields' points-tos (at the same fraction). -/
theorem TaprootSigHashMidState_fields (l : Loc) (v : txscript.v2.TaprootSigHashMidState) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashPrevOutsV1" l) v.HashPrevOutsV1' dq ∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashSequenceV1" l) v.HashSequenceV1' dq ∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashOutputsV1" l) v.HashOutputsV1' dq ∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputScriptsV1" l) v.HashInputScriptsV1' dq ∗
      typedPointsto (structFieldRef txscript.v2.TaprootSigHashMidState go!"HashInputAmountsV1" l) v.HashInputAmountsV1' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, -⟩, -⟩
  iframe

end TaprootSigHashMidState

section TxSigHashes
variable [txscript.v2.TxSigHashes.TypeAssumptions] [txscript.v2.SegwitSigHashMidstate.TypeAssumptions] [txscript.v2.TaprootSigHashMidState.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]

/-- Points-to of a `TxSigHashes`: one points-to per field (Goose `proofgen`). -/
noncomputable instance TxSigHashes_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.TxSigHashes where
  typedPointstoDef l v dq := iprop(
    "SegwitSigHashMidstate" ∷ typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" l) v.SegwitSigHashMidstate' dq ∗
    "TaprootSigHashMidState" ∷ typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" l) v.TaprootSigHashMidState' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `TxSigHashes` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance TxSigHashes_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.TxSigHashes txscript.v2.TxSigHashes.underlying := by
  solve_into_val_typed_struct

/-- Loading field `SegwitSigHashMidstate` through a `TxSigHashes` points-to (Goose `proofgen`). -/
noncomputable instance TxSigHashes_access_load_SegwitSigHashMidstate (l : Loc) (v : txscript.v2.TxSigHashes) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" l) v.SegwitSigHashMidstate' dq)
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" l) v.SegwitSigHashMidstate' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `SegwitSigHashMidstate` through a `TxSigHashes` points-to (Goose `proofgen`). -/
noncomputable instance TxSigHashes_access_store_SegwitSigHashMidstate (l : Loc) (v : txscript.v2.TxSigHashes) (y : txscript.v2.SegwitSigHashMidstate) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" l) v.SegwitSigHashMidstate' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with SegwitSigHashMidstate' := y } : txscript.v2.TxSigHashes) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `TaprootSigHashMidState` through a `TxSigHashes` points-to (Goose `proofgen`). -/
noncomputable instance TxSigHashes_access_load_TaprootSigHashMidState (l : Loc) (v : txscript.v2.TxSigHashes) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" l) v.TaprootSigHashMidState' dq)
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" l) v.TaprootSigHashMidState' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `TaprootSigHashMidState` through a `TxSigHashes` points-to (Goose `proofgen`). -/
noncomputable instance TxSigHashes_access_store_TaprootSigHashMidState (l : Loc) (v : txscript.v2.TxSigHashes) (y : txscript.v2.TaprootSigHashMidState) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" l) v.TaprootSigHashMidState' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with TaprootSigHashMidState' := y } : txscript.v2.TxSigHashes) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `TxSigHashes` points-to is its fields' points-tos (at the same fraction). -/
theorem TxSigHashes_fields (l : Loc) (v : txscript.v2.TxSigHashes) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" l) v.SegwitSigHashMidstate' dq ∗
      typedPointsto (structFieldRef txscript.v2.TxSigHashes go!"TaprootSigHashMidState" l) v.TaprootSigHashMidState' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, -⟩, -⟩
  iframe

end TxSigHashes

section taprootSigHashOptions
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions] [txscript.v2.sigHashExtFlag.TypeAssumptions]

/-- Points-to of a `taprootSigHashOptions`: one points-to per field (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.taprootSigHashOptions where
  typedPointstoDef l v dq := iprop(
    "extFlag" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"extFlag" l) v.extFlag' dq ∗
    "annexHash" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"annexHash" l) v.annexHash' dq ∗
    "tapLeafHash" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"tapLeafHash" l) v.tapLeafHash' dq ∗
    "keyVersion" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"keyVersion" l) v.keyVersion' dq ∗
    "codeSepPos" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"codeSepPos" l) v.codeSepPos' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `taprootSigHashOptions` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.taprootSigHashOptions txscript.v2.taprootSigHashOptions.underlying := by
  solve_into_val_typed_struct

/-- Loading field `extFlag` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_load_extFlag (l : Loc) (v : txscript.v2.taprootSigHashOptions) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"extFlag" l) v.extFlag' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"extFlag" l) v.extFlag' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `extFlag` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_store_extFlag (l : Loc) (v : txscript.v2.taprootSigHashOptions) (y : txscript.v2.sigHashExtFlag) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"extFlag" l) v.extFlag' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"extFlag" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with extFlag' := y } : txscript.v2.taprootSigHashOptions) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `annexHash` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_load_annexHash (l : Loc) (v : txscript.v2.taprootSigHashOptions) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"annexHash" l) v.annexHash' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"annexHash" l) v.annexHash' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `annexHash` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_store_annexHash (l : Loc) (v : txscript.v2.taprootSigHashOptions) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"annexHash" l) v.annexHash' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"annexHash" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with annexHash' := y } : txscript.v2.taprootSigHashOptions) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `tapLeafHash` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_load_tapLeafHash (l : Loc) (v : txscript.v2.taprootSigHashOptions) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"tapLeafHash" l) v.tapLeafHash' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"tapLeafHash" l) v.tapLeafHash' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `tapLeafHash` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_store_tapLeafHash (l : Loc) (v : txscript.v2.taprootSigHashOptions) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"tapLeafHash" l) v.tapLeafHash' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"tapLeafHash" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with tapLeafHash' := y } : txscript.v2.taprootSigHashOptions) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `keyVersion` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_load_keyVersion (l : Loc) (v : txscript.v2.taprootSigHashOptions) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"keyVersion" l) v.keyVersion' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"keyVersion" l) v.keyVersion' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `keyVersion` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_store_keyVersion (l : Loc) (v : txscript.v2.taprootSigHashOptions) (y : w8) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"keyVersion" l) v.keyVersion' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"keyVersion" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with keyVersion' := y } : txscript.v2.taprootSigHashOptions) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `codeSepPos` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_load_codeSepPos (l : Loc) (v : txscript.v2.taprootSigHashOptions) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"codeSepPos" l) v.codeSepPos' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"codeSepPos" l) v.codeSepPos' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `codeSepPos` through a `taprootSigHashOptions` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigHashOptions_access_store_codeSepPos (l : Loc) (v : txscript.v2.taprootSigHashOptions) (y : w32) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"codeSepPos" l) v.codeSepPos' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"codeSepPos" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with codeSepPos' := y } : txscript.v2.taprootSigHashOptions) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `taprootSigHashOptions` points-to is its fields' points-tos (at the same fraction). -/
theorem taprootSigHashOptions_fields (l : Loc) (v : txscript.v2.taprootSigHashOptions) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"extFlag" l) v.extFlag' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"annexHash" l) v.annexHash' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"tapLeafHash" l) v.tapLeafHash' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"keyVersion" l) v.keyVersion' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigHashOptions go!"codeSepPos" l) v.codeSepPos' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, -⟩, -⟩
  iframe

end taprootSigHashOptions
end

end TxscriptSighash
end
end Perennial
