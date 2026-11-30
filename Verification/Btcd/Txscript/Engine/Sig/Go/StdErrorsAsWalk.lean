import Txscript.Engine.Sig.Go.Deps
import Perennial.Proof.errors.Base

/-!
  # `errors.As`: the first-match and leaf cases, from the standard library's body

  Perennial translates `errors.As` from its Go model of `errors`
  (`Perennial.Code.errors`, built): `As` calls the tree walk `asWalk`, which
  calls `asAssign` (the semantics' `AsAssign` step: reflection's
  assignability check and store) and then looks for `As` and `Unwrap`
  methods. Perennial's `errors.As.spec` and its proofs
  (`Perennial/Proof/errors/As.lean`, `asWalk.lean`, `asAssign.lean`) are not
  built here; `Perennial.Proof.errors.Base`, which defines the predicates the
  specs use (`AsTarget`, `AsDecided`, `asAssignable`, `isLeafError`), is.
  This module re-proves the two cases the signature handlers need, following
  those proofs: the error is assignable to the target type at once (first
  match), or it is a leaf error that is not (no match, no method called).
  The function bodies are reached through `FuncUnfold` instances (fields of
  Perennial's `errors.Assumptions`). Perennial's spec also asks for
  `isPkgInit errors`; these bodies read no package state, so the triples
  here do not.

  Checked claims:
  * `typeSetContains_method`, `asTypeTyped_of_not_assignable`: Perennial's
    two helper lemmas, re-proved.
  * `wpAsAssign`: `asAssign` returns `asAssignable T ii`, storing the error
    when it is assignable and leaving the target unchanged otherwise.
  * `wpAsWalk_match`, `wpAs_match`: on an error assignable to `T`, `asWalk`
    and `As` return `true` with the error stored.
  * `wpAsWalk_leaf`, `wpAs_leaf`: on a leaf error not assignable to `T`, they
    return `false` with the target unchanged.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptEngine
namespace Sig
open _root_.Perennial.errors

/-- The type set of a one-method interface contains `t` exactly when `t`'s
method set maps the method name to the signature (Perennial's
`errors.typeSetContains_method`). -/
theorem typeSetContains_method [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] [go.Semantics]
    (t : go.GoType) (m : GoString) (sig : go.signature) :
    go.typeSetContains t (go.InterfaceType [go.MethodElem m sig]) =
      decide (methodSet t !! m = some sig) := by
  have hu : underlying (go.InterfaceType [go.MethodElem m sig]) =
      go.InterfaceType [go.MethodElem m sig] := go.is_underlying
  simp [go.typeSetContains, hu, go.typeSetElemsContains, go.typeSetElemContains]

/-- If `ii` is not assignable to `T`, `AsTypeTyped T' T ii` holds: no stored value needs a type
(Perennial's `errors.asTypeTyped_of_not_assignable`). -/
theorem asTypeTyped_of_not_assignable [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] {T' : Type} {T : go.GoType} {ii : GoInterfaceOk}
    (h : asAssignable T ii = false) : AsTypeTyped T' T ii := by
  unfold AsTypeTyped
  unfold asAssignable at h
  split
  · rename_i hI
    simp only [hI, ↓reduceIte] at h
    intro h'; rw [h] at h'; cases h'
  · rename_i hI
    simp only [hI, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
    intro h'; exact absurd h' h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [FuncUnfold errors.asAssign [] errors.asAssign.impl]

/-- `asAssign(err, target)` on a non-nil error `ii` and a valid target `*T`
returns whether `ii` is assignable to `T`, storing it into the target when it
is and leaving the target unchanged when it is not. -/
theorem wpAsAssign (ii : GoInterfaceOk) (l : Loc) {T' : Type} [ZeroVal T']
    [TypedPointsto (GF := GF) T'] {T : go.GoType} [IntoValTyped (GF := GF) T' T] (v : T')
    (hT : AsTarget T) (hdec : AsDecided T ii) (htyped : AsTypeTyped T' T ii) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.asAssign [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk (go.PointerType T) #l)))
    {{ (v' : T'), RET #(asAssignable T ii);
        l ↦ v' ∗ ⌜(asAssignable T ii = true → asStored T ii = #v') ∧
          (asAssignable T ii = false → v' = v)⌝ }} := by
  wp_start as Hl
  ihave %hl := typedPointsto_not_null $$ Hl
  have hT' : go.isInterfaceType (underlying T) = true ∨ go.typeSetContains T go.error = true := by
    rcases hT with ⟨elems, he⟩ | h
    · left; rw [he]; rfl
    · right; exact h
  have := go.InterfaceSemantics.as_assign_step ii T l hl hT' hdec
  wp_auto
  unfold asAssignable asStored
  unfold AsTypeTyped at htyped
  cases hI : go.isInterfaceType (underlying T)
  · simp only [hI, Bool.false_eq_true, ↓reduceIte] at htyped ⊢
    by_cases hty : ii.ty = T
    · obtain ⟨x, hx⟩ := htyped hty
      simp only [hty, ↓reduceIte, decide_true]
      rw [← hx]
      wp_pures
      wp_store
      wp_pures
      iapply HΦ
      iframe
      ipureintro
      simp
    · simp only [hty, ↓reduceIte, decide_false]
      wp_pures
      iapply HΦ
      iframe
      ipureintro
      simp
  · simp only [hI, ↓reduceIte] at htyped ⊢
    cases hts : go.typeSetContains ii.ty T
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_pures
      iapply HΦ
      iframe
      ipureintro
      simp
    · obtain ⟨x, hx⟩ := htyped hts
      simp only [↓reduceIte]
      rw [← hx]
      wp_pures
      wp_store
      wp_pures
      iapply HΦ
      iframe
      ipureintro
      simp

variable [FuncUnfold errors.asWalk [] errors.asWalk.impl]

/-- `asWalk(err, target)` on an error assignable to the target type returns
`true` with the error stored into the target. -/
theorem wpAsWalk_match (ii : GoInterfaceOk) (l : Loc) {T' : Type} [ZeroVal T']
    [TypedPointsto (GF := GF) T'] {T : go.GoType} [IntoValTyped (GF := GF) T' T] (v : T')
    (hT : AsTarget T) (hdec : AsDecided T ii) (hA : asAssignable T ii = true)
    (htyped : AsTypeTyped T' T ii) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.asWalk [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk (go.PointerType T) #l)))
    {{ (x : T'), RET #true; l ↦ x ∗ ⌜asStored T ii = #x⌝ }} := by
  wp_start as Hl
  wp_auto
  ihave HI : iprop(err_ptr ↦ interface.ok ii ∗ l ↦ v) $$ [err Hl]
  · iframe
  wp_for HI
  icases HI with ⟨err, Hl⟩
  wp_auto
  wp_apply wpAsAssign ii l v hT hdec htyped $$ [$Hl]
    as %v' ⟨Hl, %Hv'⟩
  rw [hA]
  wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro
  exact Hv'.1 hA

/-- `asWalk(err, target)` on a leaf error (no `As` or `Unwrap` method) not
assignable to the target type returns `false` and leaves the target unchanged. -/
theorem wpAsWalk_leaf (ii : GoInterfaceOk) (l : Loc) {T' : Type} [ZeroVal T']
    [TypedPointsto (GF := GF) T'] {T : go.GoType} [IntoValTyped (GF := GF) T' T] (v : T')
    (hT : AsTarget T) (hleaf : isLeafError ii) (hA : asAssignable T ii = false)
    (hdec : AsDecided T ii) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.asWalk [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk (go.PointerType T) #l)))
    {{ RET #false; l ↦ v }} := by
  wp_start as Hl
  wp_auto
  ihave HI : iprop(err_ptr ↦ interface.ok ii ∗ l ↦ v) $$ [err Hl]
  · iframe
  wp_for HI
  icases HI with ⟨err, Hl⟩
  wp_auto
  wp_apply wpAsAssign ii l v hT hdec (asTypeTyped_of_not_assignable hA) $$ [$Hl]
    as %v' ⟨Hl, %Hv'⟩
  rw [hA]
  obtain rfl := Hv'.2 hA
  wp_auto
  obtain ⟨hAs, hU1, hU2⟩ := hleaf
  have hAsF : go.typeSetContains ii.ty
      (go.InterfaceType [go.MethodElem go!"As" (go.Signature [go.any] false [go.bool])]) =
        false := by
    rw [typeSetContains_method]; simpa using hAs
  have hU1F : go.typeSetContains ii.ty
      (go.InterfaceType [go.MethodElem go!"Unwrap" (go.Signature [] false [go.error])]) =
        false := by
    rw [typeSetContains_method]; simpa using hU1
  have hU2F : go.typeSetContains ii.ty
      (go.InterfaceType [go.MethodElem go!"Unwrap"
        (go.Signature [] false [go.GoType.SliceType go.error])]) = false := by
    rw [typeSetContains_method]; simpa using hU2
  rw [hAsF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hU1F]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hU2F]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_for_post
  iapply HΦ
  iexact Hl

variable [FuncUnfold errors.As [] errors.As.impl]

/-- `errors.As(err, target)` on an error assignable to the target type returns
`true` with the error stored into the target. -/
theorem wpAs_match (ii : GoInterfaceOk) (l : Loc) {T' : Type} [ZeroVal T']
    [TypedPointsto (GF := GF) T'] {T : go.GoType} [IntoValTyped (GF := GF) T' T] (v : T')
    (hT : AsTarget T) (hdec : AsDecided T ii) (hA : asAssignable T ii = true)
    (htyped : AsTypeTyped T' T ii) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk (go.PointerType T) #l)))
    {{ (x : T'), RET #true; l ↦ x ∗ ⌜asStored T ii = #x⌝ }} := by
  wp_start as Hl
  wp_auto
  wp_apply wpAsWalk_match ii l v hT hdec hA htyped $$ [$Hl] as %x ⟨Hl, %Hx⟩
  iapply HΦ
  iframe
  ipureintro; exact Hx

/-- `errors.As(err, target)` on a leaf error not assignable to the target type
returns `false` and leaves the target unchanged. -/
theorem wpAs_leaf (ii : GoInterfaceOk) (l : Loc) {T' : Type} [ZeroVal T']
    [TypedPointsto (GF := GF) T'] {T : go.GoType} [IntoValTyped (GF := GF) T' T] (v : T')
    (hT : AsTarget T) (hleaf : isLeafError ii) (hA : asAssignable T ii = false)
    (hdec : AsDecided T ii) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk (go.PointerType T) #l)))
    {{ RET #false; l ↦ v }} := by
  wp_start as Hl
  wp_auto
  wp_apply wpAsWalk_leaf ii l v hT hleaf hA hdec $$ [$Hl] as Hl
  iapply HΦ
  iframe

end
end Sig
end TxscriptEngine
end Perennial
