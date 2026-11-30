import TxscriptGoose
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Struct points-to instances for the signature-opcode triples

  The signature verifiers are Go structs read and written through pointers:
  `sigVerifier` (with its embedded `baseSigVerifier` and `taprootSigVerifier`),
  the check `sigCheck` and the result `verifyResult`. A whole-struct points-to
  needs a `TypedPointsto` instance, and field loads and stores through it need
  `AccessStrict` instances; these are the instances Goose's `proofgen` emits,
  in the form of `Sighash/Struct.lean`, proved by its tactics. `X_fields`
  splits a struct points-to into its fields.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

section verifyResult
variable [txscript.v2.verifyResult.TypeAssumptions]

/-- Points-to of a `verifyResult`: one points-to per field (Goose `proofgen`). -/
noncomputable instance verifyResult_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.verifyResult where
  typedPointstoDef l v dq := iprop(
    "sigValid" ∷ typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigValid" l) v.sigValid' dq ∗
    "sigMatch" ∷ typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigMatch" l) v.sigMatch' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `verifyResult` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance verifyResult_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.verifyResult txscript.v2.verifyResult.underlying := by
  solve_into_val_typed_struct

/-- Loading field `sigValid` through a `verifyResult` points-to (Goose `proofgen`). -/
noncomputable instance verifyResult_access_load_sigValid (l : Loc) (v : txscript.v2.verifyResult) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigValid" l) v.sigValid' dq)
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigValid" l) v.sigValid' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sigValid` through a `verifyResult` points-to (Goose `proofgen`). -/
noncomputable instance verifyResult_access_store_sigValid (l : Loc) (v : txscript.v2.verifyResult) (y : Bool) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigValid" l) v.sigValid' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigValid" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sigValid' := y } : txscript.v2.verifyResult) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `sigMatch` through a `verifyResult` points-to (Goose `proofgen`). -/
noncomputable instance verifyResult_access_load_sigMatch (l : Loc) (v : txscript.v2.verifyResult) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigMatch" l) v.sigMatch' dq)
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigMatch" l) v.sigMatch' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sigMatch` through a `verifyResult` points-to (Goose `proofgen`). -/
noncomputable instance verifyResult_access_store_sigMatch (l : Loc) (v : txscript.v2.verifyResult) (y : Bool) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigMatch" l) v.sigMatch' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigMatch" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sigMatch' := y } : txscript.v2.verifyResult) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `verifyResult` points-to is its fields' points-tos (at the same fraction). -/
theorem verifyResult_fields (l : Loc) (v : txscript.v2.verifyResult) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigValid" l) v.sigValid' dq ∗
      typedPointsto (structFieldRef txscript.v2.verifyResult go!"sigMatch" l) v.sigMatch' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, -⟩, -⟩
  iframe

end verifyResult

section sigCheck
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]

/-- Points-to of a `sigCheck`: one points-to per field (Goose `proofgen`). -/
noncomputable instance sigCheck_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.sigCheck where
  typedPointstoDef l v dq := iprop(
    "kind" ∷ typedPointsto (structFieldRef txscript.v2.sigCheck go!"kind" l) v.kind' dq ∗
    "pubKey" ∷ typedPointsto (structFieldRef txscript.v2.sigCheck go!"pubKey" l) v.pubKey' dq ∗
    "sig" ∷ typedPointsto (structFieldRef txscript.v2.sigCheck go!"sig" l) v.sig' dq ∗
    "cacheSig" ∷ typedPointsto (structFieldRef txscript.v2.sigCheck go!"cacheSig" l) v.cacheSig' dq ∗
    "sigHash" ∷ typedPointsto (structFieldRef txscript.v2.sigCheck go!"sigHash" l) v.sigHash' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `sigCheck` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance sigCheck_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.sigCheck txscript.v2.sigCheck.underlying := by
  solve_into_val_typed_struct

/-- Loading field `kind` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_load_kind (l : Loc) (v : txscript.v2.sigCheck) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"kind" l) v.kind' dq)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"kind" l) v.kind' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `kind` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_store_kind (l : Loc) (v : txscript.v2.sigCheck) (y : txscript.v2.sigCheckKind) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"kind" l) v.kind' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"kind" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with kind' := y } : txscript.v2.sigCheck) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `pubKey` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_load_pubKey (l : Loc) (v : txscript.v2.sigCheck) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"pubKey" l) v.pubKey' dq)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"pubKey" l) v.pubKey' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `pubKey` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_store_pubKey (l : Loc) (v : txscript.v2.sigCheck) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"pubKey" l) v.pubKey' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"pubKey" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with pubKey' := y } : txscript.v2.sigCheck) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `sig` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_load_sig (l : Loc) (v : txscript.v2.sigCheck) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sig" l) v.sig' dq)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sig" l) v.sig' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sig` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_store_sig (l : Loc) (v : txscript.v2.sigCheck) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sig" l) v.sig' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sig" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sig' := y } : txscript.v2.sigCheck) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `cacheSig` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_load_cacheSig (l : Loc) (v : txscript.v2.sigCheck) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"cacheSig" l) v.cacheSig' dq)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"cacheSig" l) v.cacheSig' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `cacheSig` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_store_cacheSig (l : Loc) (v : txscript.v2.sigCheck) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"cacheSig" l) v.cacheSig' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"cacheSig" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with cacheSig' := y } : txscript.v2.sigCheck) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `sigHash` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_load_sigHash (l : Loc) (v : txscript.v2.sigCheck) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sigHash" l) v.sigHash' dq)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sigHash" l) v.sigHash' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sigHash` through a `sigCheck` points-to (Goose `proofgen`). -/
noncomputable instance sigCheck_access_store_sigHash (l : Loc) (v : txscript.v2.sigCheck) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sigHash" l) v.sigHash' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigCheck go!"sigHash" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sigHash' := y } : txscript.v2.sigCheck) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `sigCheck` points-to is its fields' points-tos (at the same fraction). -/
theorem sigCheck_fields (l : Loc) (v : txscript.v2.sigCheck) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.sigCheck go!"kind" l) v.kind' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigCheck go!"pubKey" l) v.pubKey' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigCheck go!"sig" l) v.sig' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigCheck go!"cacheSig" l) v.cacheSig' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigCheck go!"sigHash" l) v.sigHash' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, -⟩, -⟩
  iframe

end sigCheck

section baseSigVerifier
variable [txscript.v2.baseSigVerifier.TypeAssumptions] [txscript.v2.SigHashType.TypeAssumptions]

/-- Points-to of a `baseSigVerifier`: one points-to per field (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.baseSigVerifier where
  typedPointstoDef l v dq := iprop(
    "vm" ∷ typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"vm" l) v.vm' dq ∗
    "fullSigBytes" ∷ typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq ∗
    "sigBytes" ∷ typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"sigBytes" l) v.sigBytes' dq ∗
    "pkBytes" ∷ typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"pkBytes" l) v.pkBytes' dq ∗
    "subScript" ∷ typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"subScript" l) v.subScript' dq ∗
    "hashType" ∷ typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"hashType" l) v.hashType' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `baseSigVerifier` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.baseSigVerifier txscript.v2.baseSigVerifier.underlying := by
  solve_into_val_typed_struct

/-- Loading field `vm` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_load_vm (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"vm" l) v.vm' dq)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"vm" l) v.vm' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `vm` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_store_vm (l : Loc) (v : txscript.v2.baseSigVerifier) (y : Loc) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"vm" l) v.vm' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"vm" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with vm' := y } : txscript.v2.baseSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `fullSigBytes` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_load_fullSigBytes (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `fullSigBytes` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_store_fullSigBytes (l : Loc) (v : txscript.v2.baseSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"fullSigBytes" l) v.fullSigBytes' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"fullSigBytes" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with fullSigBytes' := y } : txscript.v2.baseSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `sigBytes` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_load_sigBytes (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"sigBytes" l) v.sigBytes' dq)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"sigBytes" l) v.sigBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sigBytes` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_store_sigBytes (l : Loc) (v : txscript.v2.baseSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"sigBytes" l) v.sigBytes' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"sigBytes" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sigBytes' := y } : txscript.v2.baseSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `pkBytes` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_load_pkBytes (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"pkBytes" l) v.pkBytes' dq)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"pkBytes" l) v.pkBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `pkBytes` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_store_pkBytes (l : Loc) (v : txscript.v2.baseSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"pkBytes" l) v.pkBytes' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"pkBytes" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with pkBytes' := y } : txscript.v2.baseSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `subScript` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_load_subScript (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"subScript" l) v.subScript' dq)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"subScript" l) v.subScript' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `subScript` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_store_subScript (l : Loc) (v : txscript.v2.baseSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"subScript" l) v.subScript' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"subScript" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with subScript' := y } : txscript.v2.baseSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `hashType` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_load_hashType (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"hashType" l) v.hashType' dq)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"hashType" l) v.hashType' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `hashType` through a `baseSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance baseSigVerifier_access_store_hashType (l : Loc) (v : txscript.v2.baseSigVerifier) (y : txscript.v2.SigHashType) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"hashType" l) v.hashType' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"hashType" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with hashType' := y } : txscript.v2.baseSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `baseSigVerifier` points-to is its fields' points-tos (at the same fraction). -/
theorem baseSigVerifier_fields (l : Loc) (v : txscript.v2.baseSigVerifier) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"vm" l) v.vm' dq ∗
      typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq ∗
      typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"sigBytes" l) v.sigBytes' dq ∗
      typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"pkBytes" l) v.pkBytes' dq ∗
      typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"subScript" l) v.subScript' dq ∗
      typedPointsto (structFieldRef txscript.v2.baseSigVerifier go!"hashType" l) v.hashType' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, H5, -⟩, -⟩
  iframe

end baseSigVerifier

section taprootSigVerifier
variable [txscript.v2.taprootSigVerifier.TypeAssumptions] [txscript.v2.SigHashType.TypeAssumptions]

/-- Points-to of a `taprootSigVerifier`: one points-to per field (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.taprootSigVerifier where
  typedPointstoDef l v dq := iprop(
    "pkBytes" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"pkBytes" l) v.pkBytes' dq ∗
    "fullSigBytes" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq ∗
    "sigBytes" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigBytes" l) v.sigBytes' dq ∗
    "hashType" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashType" l) v.hashType' dq ∗
    "sigCache" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigCache" l) v.sigCache' dq ∗
    "hashCache" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashCache" l) v.hashCache' dq ∗
    "tx" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"tx" l) v.tx' dq ∗
    "inputIndex" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"inputIndex" l) v.inputIndex' dq ∗
    "annex" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"annex" l) v.annex' dq ∗
    "prevOuts" ∷ typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"prevOuts" l) v.prevOuts' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `taprootSigVerifier` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.taprootSigVerifier txscript.v2.taprootSigVerifier.underlying := by
  solve_into_val_typed_struct

/-- Loading field `pkBytes` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_pkBytes (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"pkBytes" l) v.pkBytes' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"pkBytes" l) v.pkBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `pkBytes` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_pkBytes (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"pkBytes" l) v.pkBytes' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"pkBytes" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with pkBytes' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `fullSigBytes` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_fullSigBytes (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `fullSigBytes` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_fullSigBytes (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"fullSigBytes" l) v.fullSigBytes' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"fullSigBytes" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with fullSigBytes' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `sigBytes` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_sigBytes (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigBytes" l) v.sigBytes' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigBytes" l) v.sigBytes' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sigBytes` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_sigBytes (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigBytes" l) v.sigBytes' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigBytes" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sigBytes' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `hashType` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_hashType (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashType" l) v.hashType' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashType" l) v.hashType' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `hashType` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_hashType (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : txscript.v2.SigHashType) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashType" l) v.hashType' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashType" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with hashType' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `sigCache` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_sigCache (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigCache" l) v.sigCache' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigCache" l) v.sigCache' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `sigCache` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_sigCache (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : Loc) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigCache" l) v.sigCache' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigCache" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with sigCache' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `hashCache` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_hashCache (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashCache" l) v.hashCache' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashCache" l) v.hashCache' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `hashCache` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_hashCache (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : Loc) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashCache" l) v.hashCache' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashCache" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with hashCache' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `tx` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_tx (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"tx" l) v.tx' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"tx" l) v.tx' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `tx` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_tx (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : Loc) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"tx" l) v.tx' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"tx" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with tx' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `inputIndex` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_inputIndex (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"inputIndex" l) v.inputIndex' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"inputIndex" l) v.inputIndex' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `inputIndex` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_inputIndex (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : w64) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"inputIndex" l) v.inputIndex' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"inputIndex" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with inputIndex' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `annex` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_annex (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"annex" l) v.annex' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"annex" l) v.annex' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `annex` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_annex (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"annex" l) v.annex' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"annex" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with annex' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `prevOuts` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_load_prevOuts (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"prevOuts" l) v.prevOuts' dq)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"prevOuts" l) v.prevOuts' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `prevOuts` through a `taprootSigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance taprootSigVerifier_access_store_prevOuts (l : Loc) (v : txscript.v2.taprootSigVerifier) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"prevOuts" l) v.prevOuts' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"prevOuts" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with prevOuts' := y } : txscript.v2.taprootSigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `taprootSigVerifier` points-to is its fields' points-tos (at the same fraction). -/
theorem taprootSigVerifier_fields (l : Loc) (v : txscript.v2.taprootSigVerifier) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"pkBytes" l) v.pkBytes' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"fullSigBytes" l) v.fullSigBytes' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigBytes" l) v.sigBytes' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashType" l) v.hashType' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"sigCache" l) v.sigCache' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"hashCache" l) v.hashCache' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"tx" l) v.tx' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"inputIndex" l) v.inputIndex' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"annex" l) v.annex' dq ∗
      typedPointsto (structFieldRef txscript.v2.taprootSigVerifier go!"prevOuts" l) v.prevOuts' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, -⟩, -⟩
  iframe

end taprootSigVerifier

section sigVerifier
variable [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions] [txscript.v2.baseSigVerifier.TypeAssumptions] [txscript.v2.taprootSigVerifier.TypeAssumptions] [txscript.v2.SigHashType.TypeAssumptions]

/-- Points-to of a `sigVerifier`: one points-to per field (Goose `proofgen`). -/
noncomputable instance sigVerifier_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.sigVerifier where
  typedPointstoDef l v dq := iprop(
    "kind" ∷ typedPointsto (structFieldRef txscript.v2.sigVerifier go!"kind" l) v.kind' dq ∗
    "base" ∷ typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' dq ∗
    "taproot" ∷ typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot' dq ∗
    "vm" ∷ typedPointsto (structFieldRef txscript.v2.sigVerifier go!"vm" l) v.vm' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `sigVerifier` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance sigVerifier_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.sigVerifier txscript.v2.sigVerifier.underlying := by
  solve_into_val_typed_struct

/-- Loading field `kind` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_load_kind (l : Loc) (v : txscript.v2.sigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"kind" l) v.kind' dq)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"kind" l) v.kind' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `kind` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_store_kind (l : Loc) (v : txscript.v2.sigVerifier) (y : txscript.v2.sigVerifierKind) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"kind" l) v.kind' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"kind" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with kind' := y } : txscript.v2.sigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `base` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_load_base (l : Loc) (v : txscript.v2.sigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' dq)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `base` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_store_base (l : Loc) (v : txscript.v2.sigVerifier) (y : txscript.v2.baseSigVerifier) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with base' := y } : txscript.v2.sigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `taproot` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_load_taproot (l : Loc) (v : txscript.v2.sigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot' dq)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `taproot` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_store_taproot (l : Loc) (v : txscript.v2.sigVerifier) (y : txscript.v2.taprootSigVerifier) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with taproot' := y } : txscript.v2.sigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `vm` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_load_vm (l : Loc) (v : txscript.v2.sigVerifier) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"vm" l) v.vm' dq)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"vm" l) v.vm' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `vm` through a `sigVerifier` points-to (Goose `proofgen`). -/
noncomputable instance sigVerifier_access_store_vm (l : Loc) (v : txscript.v2.sigVerifier) (y : Loc) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"vm" l) v.vm' (DFrac.own 1))
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"vm" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with vm' := y } : txscript.v2.sigVerifier) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- A `sigVerifier` points-to is its fields' points-tos (at the same fraction). -/
theorem sigVerifier_fields (l : Loc) (v : txscript.v2.sigVerifier) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.sigVerifier go!"kind" l) v.kind' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot' dq ∗
      typedPointsto (structFieldRef txscript.v2.sigVerifier go!"vm" l) v.vm' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, -⟩
  iframe

/-- Lend out the `base` field of a `sigVerifier` points-to (full ownership),
with a wand that closes it again. -/
theorem sigVerifier_base_acc (l : Loc) (v : txscript.v2.sigVerifier) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' (DFrac.own 1) ∗
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"base" l) v.base' (DFrac.own 1) -∗
        typedPointsto l v (DFrac.own 1)) := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, %Hnn⟩
  iframe
  iintro H1
  iframe
  ipureintro; exact Hnn

end sigVerifier
end

end Sig
end TxscriptEngine
end
end Perennial
