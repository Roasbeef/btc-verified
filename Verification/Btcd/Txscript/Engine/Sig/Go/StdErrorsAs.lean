import Txscript.Engine.Sig.Go.StdErrorsAsWalk

/-!
  # `errors.As` on the two error kinds of the signature handlers

  The signature handlers call `errors.As(err, &scriptErr)` with a target of
  type `*txscript.Error`, on a script `Error` value or on `errECDSAParse`
  (`var errECDSAParse = errors.New(...)` in `sigvalidate.go`). `SigDeps`
  takes the two outcomes as the fields `errorsAsScript` (true) and
  `errorsAsEcdsa` (false). With the generic triples of
  `StdErrorsAsWalk.lean`, they follow from facts about the types:

  * `txscript.Error` is a named struct type (not an interface), named
    without type arguments, whose method set has `Error() string`; so it is
    a valid target (`AsTarget`), a script `Error` value is assignable to it
    and the model decides that (`AsDecided`).
  * `*errors.errorString`, the dynamic type of an `errors.New` value, has
    only the method `Error`, so it is a leaf error (`isLeafError`), and it
    is a pointer type, not `txscript.Error`, so it is not assignable.

  `wpErrorsAsScript` is the statement of `SigDeps.errorsAsScript`.
  `SigDeps.errorsAsEcdsa` is stated for the value `ecdsaErr`, of which
  `SigDeps` only says it is non-nil; `wpErrorsAsEcdsa` proves the field for
  any `ecdsaErr` that is an `errors.New` value, that is an interface value
  of dynamic type `*errors.errorString`. That `errECDSAParse` holds such a
  value is a fact of package initialisation (see `Init/`).

  Checked claims:
  * `underlying_error_ty`, `isInterfaceType_error_ty`, `identByName_error_ty`,
    `asTarget_error_ty`: `txscript.Error`'s underlying type is its struct
    type, not an interface, it is identified by name, and it is a valid
    `errors.As` target.
  * `isLeafError_errorString`, `errorString_ne_error_ty`,
    `asAssignable_errorString`, `asDecided_errorString`: an `errors.New`
    value is a leaf error, not assignable to `txscript.Error`, and the model
    decides that.
  * `wpErrorsAsScript`: `errors.As` on a script `Error` value with a
    `*txscript.Error` target returns `true` (`SigDeps.errorsAsScript`).
  * `wpErrorsAsErrorString`, `wpErrorsAsEcdsa`: on an `errors.New` value it
    returns `false` and leaves the target unchanged (`SigDeps.errorsAsEcdsa`
    for such an `ecdsaErr`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Sig
open _root_.Perennial.errors

/-- `txscript.Error` is identified by its name: a defined type without type
arguments. -/
theorem identByName_error_ty [GooseExts] [GoGlobalContext] :
    go.identByName txscript.v2.Error.ty = true := by
  unfold txscript.v2.Error.ty; rfl

/-- A pointer to `errors.errorString` is a different Go type from
`txscript.Error`. -/
theorem errorString_ne_error_ty [GooseExts] [GoGlobalContext] :
    (go.PointerType errors.errorString.ty) ≠ txscript.v2.Error.ty := by
  unfold txscript.v2.Error.ty; simp

section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.Semantics]
variable [txscript.v2.Error.TypeAssumptions]

/-- The underlying type of `txscript.Error` is its struct type. -/
theorem underlying_error_ty :
    underlying txscript.v2.Error.ty = txscript.v2.Error.underlying := by
  rw [go.UnderlyingDirectedEq.underlying_unfold]
  exact go.is_underlying

/-- The underlying type of `txscript.Error` is not an interface type. -/
theorem isInterfaceType_error_ty :
    go.isInterfaceType (underlying txscript.v2.Error.ty) = false := by
  rw [underlying_error_ty]; rfl

/-- `txscript.Error` implements `error`, so it is a valid element type of an
`errors.As` target. -/
theorem asTarget_error_ty : AsTarget txscript.v2.Error.ty := by
  right
  go_type_set

variable [errors.errorString.TypeAssumptions]

omit [txscript.v2.Error.TypeAssumptions] in
/-- An `errors.New` value (dynamic type `*errorString`) has neither an
`As(any) bool` nor an `Unwrap` method: it is a leaf error. -/
theorem isLeafError_errorString (p : Loc) :
    isLeafError ⟨go.PointerType errors.errorString.ty, #p⟩ := by
  have h1 : go.typeSetContains (go.PointerType errors.errorString.ty)
      (go.InterfaceType [go.MethodElem go!"As" (go.Signature [go.any] false [go.bool])]) =
        false := by go_type_set
  have h2 : go.typeSetContains (go.PointerType errors.errorString.ty)
      (go.InterfaceType [go.MethodElem go!"Unwrap" (go.Signature [] false [go.error])]) =
        false := by go_type_set
  have h3 : go.typeSetContains (go.PointerType errors.errorString.ty)
      (go.InterfaceType [go.MethodElem go!"Unwrap"
        (go.Signature [] false [go.GoType.SliceType go.error])]) = false := by go_type_set
  rw [typeSetContains_method] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3

omit [errors.errorString.TypeAssumptions] in
/-- An `errors.New` value is not assignable to `txscript.Error`. -/
theorem asAssignable_errorString (p : Loc) :
    asAssignable txscript.v2.Error.ty ⟨go.PointerType errors.errorString.ty, #p⟩ = false := by
  simp [asAssignable, isInterfaceType_error_ty, errorString_ne_error_ty]

omit [errors.errorString.TypeAssumptions] in
/-- The model decides whether an `errors.New` value is assignable to
`txscript.Error`: the two types have different underlying types. -/
theorem asDecided_errorString (p : Loc) :
    AsDecided txscript.v2.Error.ty ⟨go.PointerType errors.errorString.ty, #p⟩ := by
  intro _
  refine ⟨fun h => absurd h errorString_ne_error_ty, fun _ => ?_⟩
  rw [underlying_error_ty]
  have hp : underlying (go.PointerType errors.errorString.ty) =
      go.PointerType errors.errorString.ty := go.is_underlying
  rw [hp]
  simp [txscript.v2.Error.underlying]

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold errors.asAssign [] errors.asAssign.impl]
variable [FuncUnfold errors.asWalk [] errors.asWalk.impl]
variable [FuncUnfold errors.As [] errors.As.impl]

/-- `errors.As(err, &scriptErr)` on a script `Error` value with a target
`*txscript.Error` returns `true` and leaves the target holding some `Error`
(the statement of `SigDeps.errorsAsScript`). -/
theorem wpErrorsAsScript (code : w64) (d : GoString) (l : Loc) (v : txscript.v2.Error) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As []))
        (Val #(interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk code d))))
        (Val #(interface.mkOk (go.PointerType txscript.v2.Error.ty) #l)))
    {{ RET #true; ∃ v' : txscript.v2.Error, l ↦ v' }} := by
  have hA : asAssignable txscript.v2.Error.ty
      ⟨txscript.v2.Error.ty, #(txscript.v2.Error.mk code d)⟩ = true := by
    simp [asAssignable, isInterfaceType_error_ty]
  have hdec : AsDecided txscript.v2.Error.ty
      ⟨txscript.v2.Error.ty, #(txscript.v2.Error.mk code d)⟩ := by
    intro _
    exact ⟨fun _ => identByName_error_ty, fun h => absurd rfl h⟩
  have htyped : AsTypeTyped txscript.v2.Error txscript.v2.Error.ty
      ⟨txscript.v2.Error.ty, #(txscript.v2.Error.mk code d)⟩ := by
    unfold AsTypeTyped
    simp only [isInterfaceType_error_ty, Bool.false_eq_true, ↓reduceIte]
    exact fun _ => ⟨_, rfl⟩
  iintro %Φ Hl HΦ
  iapply (wpAs_match _ l v asTarget_error_ty hdec hA htyped) $$ Hl
  inext
  iintro %x ⟨Hl, -⟩
  iapply HΦ
  iexists x
  iexact Hl

variable [errors.errorString.TypeAssumptions]

/-- `errors.As(err, &scriptErr)` on an `errors.New` value (a pointer `p` to an
`errorString`) with a target `*txscript.Error` returns `false` and leaves the
target unchanged. -/
theorem wpErrorsAsErrorString (p l : Loc) (v : txscript.v2.Error) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As []))
        (Val #(interface.mkOk (go.PointerType errors.errorString.ty) #p)))
        (Val #(interface.mkOk (go.PointerType txscript.v2.Error.ty) #l)))
    {{ RET #false; l ↦ v }} :=
  wpAs_leaf _ l v asTarget_error_ty (isLeafError_errorString p) (asAssignable_errorString p)
    (asDecided_errorString p)

/-- If `ecdsaErr` is an `errors.New` value, `errors.As(ecdsaErr, &scriptErr)`
returns `false` and leaves the target unchanged (the statement of
`SigDeps.errorsAsEcdsa`). -/
theorem wpErrorsAsEcdsa (ecdsaErr : GoInterface) (p : Loc)
    (hErr : ecdsaErr = interface.mkOk (go.PointerType errors.errorString.ty) #p)
    (l : Loc) (v : txscript.v2.Error) :
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As [])) (Val #ecdsaErr))
        (Val #(interface.mkOk (go.PointerType txscript.v2.Error.ty) #l)))
    {{ RET #false; l ↦ v }} := by
  subst hErr
  exact wpErrorsAsErrorString p l v

end
end Sig
end TxscriptEngine
end Perennial
