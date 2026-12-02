import Txscript.Crypto.Secp.Arith

/-!
  # Further contracts for the Schnorr and taproot leaves

  The x-only key parser, the BIP340 verifier and the taproot tweak call
  operations that the ECDSA leaf does not: the in-place field
  multiplication `Mul`, `AddInt`, `Inverse` (through `JacobianPoint.ToAffine`),
  `PutBytesUnchecked`, `SetByteSlice`, the scalar `Set` (proved from its body,
  `wpScalarSet` in `Copy.lean`, so not a field of `SecpSchnorrArith`) and
  `Negate`, and `fmt`'s
  `Errorf` and `Sprintf` on their error paths. As in `Arith.lean`, each is a
  Texan triple stating what dcrd documents, with the documented
  precondition, and they are hypotheses (fields of `SecpSchnorrArith`).

  The typed points-to of secp256k1/v4's schnorr `Error` (two fields) is
  stated here, as Goose's `proofgen` states it for the other structs.

  `SchnorrFacts` holds the two facts about the numbers that the proofs use:
  `p` is prime (so `a^(p-2)` inverts a unit), and multiplying a point on the
  curve by `n - e` gives the negation of `e` times it (the curve's points
  have order dividing `n`). `BtcLean` now proves the first (`fieldPrime_prime`)
  and, for a point `P` with `n⋅P = O`, the second (`Point.smul_groupOrder_sub`
  in `BtcLean/Crypto/Secp256k1/Order.lean`, alongside `groupOrder_prime`,
  `Point.add_onCurve`, `Point.smul_onCurve` and the group law in
  `GroupLaw.lean`). The structure still takes both as fields until it is
  wired to those theorems, and `smul_neg` is stated for every point on the
  curve, which needs the unproved cofactor-1 fact (issue 21).
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

section fmt
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `fmt.Errorf(format, args...)` returns a non-nil error. -/
def ErrorfContract : Prop :=
  ∀ (f : GoString) (args : GoSlice),
    {{ (True : IProp GF) }}
      (App (App (Val #(functions fmt.Errorf [])) (Val #f)) (Val #args))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ }}

/-- `fmt.Sprintf(format, args...)` returns a string. -/
def SprintfContract : Prop :=
  ∀ (f : GoString) (args : GoSlice),
    {{ (True : IProp GF) }}
      (App (App (Val #(functions fmt.Sprintf [])) (Val #f)) (Val #args))
    {{ (r : GoString), RET #r; True }}

end fmt

section errorInst
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The points-to of a `secp256k1/v4/schnorr.Error`: its two fields. -/
noncomputable instance schnorrError_typed_pointsto [secp256k1.v4.schnorr.Error.TypeAssumptions] :
    TypedPointsto (GF := GF) secp256k1.v4.schnorr.Error where
  typedPointstoDef l v dq := iprop(
    "Err" ∷ typedPointsto (structFieldRef secp256k1.v4.schnorr.Error go!"Err" l) v.Err' dq ∗
    "Description" ∷
      typedPointsto (structFieldRef secp256k1.v4.schnorr.Error go!"Description" l)
        v.Description' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- Loads and stores of a `secp256k1/v4/schnorr.Error`. -/
noncomputable instance schnorrError_into_val_typed [secp256k1.v4.schnorr.Error.TypeAssumptions] :
    IntoValTypedUnderlying (GF := GF) secp256k1.v4.schnorr.Error
      secp256k1.v4.schnorr.Error.underlying := by
  solve_into_val_typed_struct

end errorInst

section contracts
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]

/-- `f.Mul(a)` for `f`, `a` of magnitude at most 8 stores a value of magnitude 2
congruent to `f·a` and returns `f`. -/
def FieldMulContract : Prop :=
  ∀ (f a : Loc) (v w : secp256k1.v4.FieldVal) (dq : DFrac), FvMag 8 v → FvMag 8 w →
    {{ (f ↦ v ∗ a ↦{dq} w : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Mul" #f))
        (Val #a))
    {{ (u : secp256k1.v4.FieldVal), RET #f; f ↦ u ∗ a ↦{dq} w ∗
        ⌜FvMag 2 u ∧ fvNat u % fieldPrime = fvNat v * fvNat w % fieldPrime⌝ }}

/-- `f.AddInt(ui)` for `f` of magnitude `m ≤ 31` adds `ui` and returns `f`; the
result has magnitude `m + 1`. -/
def FieldAddIntContract : Prop :=
  ∀ (f : Loc) (v : secp256k1.v4.FieldVal) (ui : w16) (m : Nat), FvMag m v → m ≤ 31 →
    {{ (f ↦ v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"AddInt" #f))
        (Val #ui))
    {{ (u : secp256k1.v4.FieldVal), RET #f; f ↦ u ∗
        ⌜FvMag (m + 1) u ∧ fvNat u = fvNat v + ui.toNat⌝ }}

/-- `f.Inverse()` for `f` of magnitude at most 8 stores a value of magnitude 2
congruent to `f^(p-2)` and returns `f`. -/
def FieldInverseContract : Prop :=
  ∀ (f : Loc) (v : secp256k1.v4.FieldVal), FvMag 8 v →
    {{ (f ↦ v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Inverse" #f))
        (Val #()))
    {{ (u : secp256k1.v4.FieldVal), RET #f; f ↦ u ∗
        ⌜FvMag 2 u ∧ fvNat u % fieldPrime = fvNat v ^ (fieldPrime - 2) % fieldPrime⌝ }}

/-- `f.PutBytesUnchecked(b)` for a normalized `f` and a slice of at least 32
bytes writes the 32-byte big-endian encoding of `f` to the slice's first 32
bytes. -/
def FieldPutBytesUncheckedContract : Prop :=
  ∀ (f : Loc) (s : GoSlice) (v : secp256k1.v4.FieldVal) (bs : List w8) (dq : DFrac),
    FvNorm v → 32 ≤ bs.length →
    {{ (f ↦{dq} v ∗ s ↦* bs : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty)
        go!"PutBytesUnchecked" #f)) (Val #s))
    {{ RET #(); f ↦{dq} v ∗ s ↦* (ofU8 (bytesOfNat 32 (fvNat v)) ++ bs.drop 32) }}

/-- `s.Set(a)` copies `*a` into `*s` and returns `s`. -/
def ScalarSetContract : Prop :=
  ∀ (s a : Loc) (v0 v : secp256k1.v4.ModNScalar) (dq : DFrac),
    {{ (s ↦ v0 ∗ a ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"Set" #s))
        (Val #a))
    {{ RET #s; s ↦ v ∗ a ↦{dq} v }}

/-- `s.Negate()` stores `(n - s) mod n` and returns `s`. -/
def ScalarNegateContract : Prop :=
  ∀ (s : Loc) (v : secp256k1.v4.ModNScalar), MsValid v →
    {{ (s ↦ v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"Negate" #s))
        (Val #()))
    {{ (u : secp256k1.v4.ModNScalar), RET #s; s ↦ u ∗
        ⌜MsValid u ∧ msNat u = (groupOrder - msNat v) % groupOrder⌝ }}

end contracts

/-- The further field and scalar operations and the `fmt` calls of the
Schnorr and taproot leaves, as contracts. -/
structure SecpSchnorrArith [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics]
    [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions] :
    Prop where
  /-- `FieldVal.Mul` for magnitudes at most 8. -/
  fieldMul : FieldMulContract GF
  /-- `FieldVal.AddInt` for magnitude at most 31. -/
  fieldAddInt : FieldAddIntContract GF
  /-- `FieldVal.Inverse` for magnitude at most 8. -/
  fieldInverse : FieldInverseContract GF
  /-- `FieldVal.PutBytesUnchecked` on a normalized value. -/
  fieldPutBytesUnchecked : FieldPutBytesUncheckedContract GF
  /-- `FieldVal.SetByteSlice` reads at most 32 bytes and reports `x ≥ p`. -/
  fieldSetByteSlice : FieldSetByteSliceContract GF
  /-- `ModNScalar.Negate` negates modulo `n`. -/
  scalarNegate : ScalarNegateContract GF
  /-- `fmt.Errorf` returns a non-nil error. -/
  errorf : ErrorfContract GF
  /-- `fmt.Sprintf` returns a string. -/
  sprintf : SprintfContract GF

/-- The facts about `p`, `n` and the group law that the Schnorr proofs assume. -/
structure SchnorrFacts : Prop where
  /-- `p` is prime. -/
  prime : Nat.Prime fieldPrime
  /-- For a point on the curve, `(n - e)⋅P = -(e⋅P)`. -/
  smul_neg : ∀ {P : Point}, P.OnCurve → ∀ e, e < groupOrder →
    Point.smul ((groupOrder - e) % groupOrder) P = (Point.smul e P).neg

end TxscriptSecp
end Perennial
