import Txscript.Crypto.Secp.Repr

/-!
  # Contracts for the secp256k1/v4 field, scalar and group operations

  The protocol proofs (the ECDSA verifier, the key parsers, the Schnorr
  verifier) call the operations below and are proved from these contracts.
  Each contract is a Texan triple about the Go method or function value,
  stated over the representation of `Repr.lean`: what the result denotes
  modulo `p` or `n`, and the magnitude and normalisation dcrd documents for
  it. They are hypotheses (fields of `SecpArith` and `SecpGroup`), never
  axioms. Each states only what dcrd's documentation promises, with the
  documented precondition:

  * the field operations (`FieldVal`): `Normalize` for magnitude at most 32
    (dcrd's maximum); `Mul2` and `SquareVal` for inputs of magnitude at most
    8, with an output of magnitude 2 (dcrd's "magnitude 1, denormalized": the
    third limb may exceed `2^26 - 1` by the final carry); `Add` for a sum of
    magnitudes at most 32, which adds the limbs; the comparisons and the
    parity on normalized values; `SetBytes`/`SetByteSlice`, which do not
    reduce and report `x ≥ p`; `Set` (proved from its body, `wpFieldSet` in
    `Copy.lean`, so not a field of `SecpArith`) and `SetInt`;
  * the scalar operations (`ModNScalar`), which keep every value below `n`:
    `SetBytes`/`SetByteSlice` reduce modulo `n` and report `x ≥ n`; `Mul2`;
    `InverseValNonConst` returns `a^(n-2) mod n` (`Ecdsa.scalarInv`, the
    inverse because `n` is prime): stated here, proved from its body in
    `ScalarInverse.lean` given `InverseCandidateContract`, which is all that
    is assumed of its `math/big` helper;
    `PutBytes` writes the 32-byte big-endian encoding; `IsZero`; `Set`;
  * the group operations on Jacobian points (`SecpGroup`):
    `ScalarBaseMultNonConst(k)` represents `k⋅G`; `ScalarMultNonConst(k, Q)`
    represents `k⋅Q` for an affine `Q` on the curve; `AddNonConst(P₁, P₂)`
    represents `P₁ + P₂` for points on the curve. The results are those of
    the Lean rule's `Point.smul` and `Point.add`.

  Receivers and arguments are distinct locations, as at every call site the
  protocol proofs reach; aliasing calls (`f.Mul(val)`, `AddNonConst(q, p, q)`)
  are not covered.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

section contracts
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

/-! ### `FieldVal` -/

/-- `f.Set(a)` copies `*a` into `*f` and returns `f`. -/
def FieldSetContract : Prop :=
  ∀ (f a : Loc) (v0 v : secp256k1.v4.FieldVal) (dq : DFrac),
    {{ (f ↦ v0 ∗ a ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Set" #f))
        (Val #a))
    {{ RET #f; f ↦ v ∗ a ↦{dq} v }}

/-- `f.SetInt(ui)` stores the normalized value `ui` and returns `f`. -/
def FieldSetIntContract : Prop :=
  ∀ (f : Loc) (v0 : secp256k1.v4.FieldVal) (ui : w16),
    {{ (f ↦ v0 : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"SetInt" #f))
        (Val #ui))
    {{ (v : secp256k1.v4.FieldVal), RET #f; f ↦ v ∗ ⌜FvNorm v ∧ fvNat v = ui.toNat⌝ }}

/-- `f.SetBytes(b)` packs the 32 big-endian bytes `x` into the limbs and
returns 1 if `x ≥ p`, else 0; when `x < p` the value is normalized and is `x`. -/
def FieldSetBytesContract : Prop :=
  ∀ (f b : Loc) (v0 : secp256k1.v4.FieldVal) (bs : GoArray w8 32) (dq : DFrac),
    bs.arr.length = 32 →
    {{ (f ↦ v0 ∗ b ↦{dq} bs : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"SetBytes" #f))
        (Val #b))
    {{ (v : secp256k1.v4.FieldVal),
        RET #(if fieldPrime ≤ natOfBytes (toU8 bs.arr) then (1 : w32) else 0);
        f ↦ v ∗ b ↦{dq} bs ∗
        ⌜natOfBytes (toU8 bs.arr) < fieldPrime → FvNorm v ∧ fvNat v = natOfBytes (toU8 bs.arr)⌝ }}

/-- `f.SetByteSlice(s)` reads the first (at most) 32 bytes as a big-endian `x`
and returns whether `x ≥ p`; when `x < p` the value is normalized and is `x`. -/
def FieldSetByteSliceContract : Prop :=
  ∀ (f : Loc) (s : GoSlice) (v0 : secp256k1.v4.FieldVal) (bs : List w8) (dq : DFrac),
    {{ (f ↦ v0 ∗ s ↦*{dq} bs : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"SetByteSlice" #f))
        (Val #s))
    {{ (v : secp256k1.v4.FieldVal),
        RET #(decide (fieldPrime ≤ natOfBytes (toU8 (bs.take 32))));
        f ↦ v ∗ s ↦*{dq} bs ∗
        ⌜natOfBytes (toU8 (bs.take 32)) < fieldPrime →
          FvNorm v ∧ fvNat v = natOfBytes (toU8 (bs.take 32))⌝ }}

/-- `f.IsZero()` on a normalized value returns whether it is zero. -/
def FieldIsZeroContract : Prop :=
  ∀ (f : Loc) (v : secp256k1.v4.FieldVal) (dq : DFrac), FvNorm v →
    {{ (f ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"IsZero" #f))
        (Val #()))
    {{ RET #(decide (fvNat v = 0)); f ↦{dq} v }}

/-- `f.IsOdd()` on a normalized value returns whether it is odd. -/
def FieldIsOddContract : Prop :=
  ∀ (f : Loc) (v : secp256k1.v4.FieldVal) (dq : DFrac), FvNorm v →
    {{ (f ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"IsOdd" #f))
        (Val #()))
    {{ RET #(decide (fvNat v % 2 = 1)); f ↦{dq} v }}

/-- `f.Equals(a)` on two normalized values returns whether they are equal. -/
def FieldEqualsContract : Prop :=
  ∀ (f a : Loc) (v w : secp256k1.v4.FieldVal) (dq dq' : DFrac), FvNorm v → FvNorm w →
    {{ (f ↦{dq} v ∗ a ↦{dq'} w : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Equals" #f))
        (Val #a))
    {{ RET #(decide (fvNat v = fvNat w)); f ↦{dq} v ∗ a ↦{dq'} w }}

/-- `f.IsGtOrEqPrimeMinusOrder()` on a normalized value returns whether it is
at least `p - n`. -/
def FieldIsGtOrEqPrimeMinusOrderContract : Prop :=
  ∀ (f : Loc) (v : secp256k1.v4.FieldVal) (dq : DFrac), FvNorm v →
    {{ (f ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty)
        go!"IsGtOrEqPrimeMinusOrder" #f)) (Val #()))
    {{ RET #(decide (fieldPrime - groupOrder ≤ fvNat v)); f ↦{dq} v }}

/-- `f.Normalize()` on a value of magnitude at most 32 stores its normalized
form (the value modulo `p`) and returns `f`. -/
def FieldNormalizeContract : Prop :=
  ∀ (f : Loc) (v : secp256k1.v4.FieldVal), FvMag 32 v →
    {{ (f ↦ v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Normalize" #f))
        (Val #()))
    {{ (w : secp256k1.v4.FieldVal), RET #f; f ↦ w ∗
        ⌜FvNorm w ∧ fvNat w = fvNat v % fieldPrime⌝ }}

/-- `f.SquareVal(a)` for `a` of magnitude at most 8 stores a value of magnitude
2 congruent to `a²` and returns `f`. -/
def FieldSquareValContract : Prop :=
  ∀ (f a : Loc) (v0 v : secp256k1.v4.FieldVal) (dq : DFrac), FvMag 8 v →
    {{ (f ↦ v0 ∗ a ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"SquareVal" #f))
        (Val #a))
    {{ (w : secp256k1.v4.FieldVal), RET #f; f ↦ w ∗ a ↦{dq} v ∗
        ⌜FvMag 2 w ∧ fvNat w % fieldPrime = fvNat v * fvNat v % fieldPrime⌝ }}

/-- `f.Mul2(a, b)` for `a`, `b` of magnitude at most 8 stores a value of
magnitude 2 congruent to `a·b` and returns `f`. -/
def FieldMul2Contract : Prop :=
  ∀ (f a b : Loc) (v0 va vb : secp256k1.v4.FieldVal) (dqa dqb : DFrac),
    FvMag 8 va → FvMag 8 vb →
    {{ (f ↦ v0 ∗ a ↦{dqa} va ∗ b ↦{dqb} vb : IProp GF) }}
      (App (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Mul2" #f))
        (Val #a)) (Val #b))
    {{ (w : secp256k1.v4.FieldVal), RET #f; f ↦ w ∗ a ↦{dqa} va ∗ b ↦{dqb} vb ∗
        ⌜FvMag 2 w ∧ fvNat w % fieldPrime = fvNat va * fvNat vb % fieldPrime⌝ }}

/-- `f.Add(a)` for magnitudes `m₁ + m₂ ≤ 32` adds the limbs (so the values) and
returns `f`. -/
def FieldAddContract : Prop :=
  ∀ (f a : Loc) (v w : secp256k1.v4.FieldVal) (dq : DFrac) (m₁ m₂ : Nat),
    FvMag m₁ v → FvMag m₂ w → m₁ + m₂ ≤ 32 →
    {{ (f ↦ v ∗ a ↦{dq} w : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Add" #f))
        (Val #a))
    {{ (u : secp256k1.v4.FieldVal), RET #f; f ↦ u ∗ a ↦{dq} w ∗
        ⌜FvMag (m₁ + m₂) u ∧ fvNat u = fvNat v + fvNat w⌝ }}

/-! ### `ModNScalar` -/

/-- `s.SetBytes(b)` stores the 32 big-endian bytes `x` reduced modulo `n` and
returns 1 if `x ≥ n`, else 0. -/
def ScalarSetBytesContract : Prop :=
  ∀ (s b : Loc) (v0 : secp256k1.v4.ModNScalar) (bs : GoArray w8 32) (dq : DFrac),
    bs.arr.length = 32 →
    {{ (s ↦ v0 ∗ b ↦{dq} bs : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"SetBytes" #s))
        (Val #b))
    {{ (v : secp256k1.v4.ModNScalar),
        RET #(if groupOrder ≤ natOfBytes (toU8 bs.arr) then (1 : w32) else 0);
        s ↦ v ∗ b ↦{dq} bs ∗ ⌜MsValid v ∧ msNat v = natOfBytes (toU8 bs.arr) % groupOrder⌝ }}

/-- `s.SetByteSlice(b)` stores the first (at most) 32 bytes, read big-endian,
reduced modulo `n`, and returns whether they were at least `n`. -/
def ScalarSetByteSliceContract : Prop :=
  ∀ (s : Loc) (sl : GoSlice) (v0 : secp256k1.v4.ModNScalar) (bs : List w8) (dq : DFrac),
    {{ (s ↦ v0 ∗ sl ↦*{dq} bs : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"SetByteSlice"
        #s)) (Val #sl))
    {{ (v : secp256k1.v4.ModNScalar),
        RET #(decide (groupOrder ≤ natOfBytes (toU8 (bs.take 32))));
        s ↦ v ∗ sl ↦*{dq} bs ∗
        ⌜MsValid v ∧ msNat v = natOfBytes (toU8 (bs.take 32)) % groupOrder⌝ }}

/-- `s.IsZero()` returns whether the scalar is zero. -/
def ScalarIsZeroContract : Prop :=
  ∀ (s : Loc) (v : secp256k1.v4.ModNScalar) (dq : DFrac), MsValid v →
    {{ (s ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"IsZero" #s))
        (Val #()))
    {{ RET #(decide (msNat v = 0)); s ↦{dq} v }}

/-- `s.Mul2(a, b)` stores `a·b mod n` and returns `s`. -/
def ScalarMul2Contract : Prop :=
  ∀ (s a b : Loc) (v0 va vb : secp256k1.v4.ModNScalar) (dqa dqb : DFrac),
    MsValid va → MsValid vb →
    {{ (s ↦ v0 ∗ a ↦{dqa} va ∗ b ↦{dqb} vb : IProp GF) }}
      (App (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"Mul2" #s))
        (Val #a)) (Val #b))
    {{ (v : secp256k1.v4.ModNScalar), RET #s; s ↦ v ∗ a ↦{dqa} va ∗ b ↦{dqb} vb ∗
        ⌜MsValid v ∧ msNat v = msNat va * msNat vb % groupOrder⌝ }}

/-- `s.InverseValNonConst(a)` stores `a^(n-2) mod n`, the inverse of a nonzero
`a` (and 0 for 0), and returns `s`. -/
def ScalarInverseValNonConstContract : Prop :=
  ∀ (s a : Loc) (v0 va : secp256k1.v4.ModNScalar) (dq : DFrac), MsValid va →
    {{ (s ↦ v0 ∗ a ↦{dq} va : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty)
        go!"InverseValNonConst" #s)) (Val #a))
    {{ (v : secp256k1.v4.ModNScalar), RET #s; s ↦ v ∗ a ↦{dq} va ∗
        ⌜MsValid v ∧ msNat v = Ecdsa.scalarInv (msNat va)⌝ }}

/-- `inverseCandidate(b)` returns some 32 bytes and gives `b` back. It is the
one function of the scalar inverse that stays untranslated (it calls
`math/big`); `inverseValChecked` checks its result before using it, so
nothing is assumed about the bytes it returns. -/
def InverseCandidateContract : Prop :=
  ∀ (b : Loc) (bs : GoArray w8 32) (dq : DFrac),
    {{ (b ↦{dq} bs : IProp GF) }}
      (App (Val #(functions secp256k1.v4.inverseCandidate [])) (Val #b))
    {{ (c : GoArray w8 32), RET #c; b ↦{dq} bs ∗ ⌜c.arr.length = 32⌝ }}

/-- `s.PutBytes(b)` writes the 32-byte big-endian encoding of the scalar. -/
def ScalarPutBytesContract : Prop :=
  ∀ (s b : Loc) (v : secp256k1.v4.ModNScalar) (bs0 : GoArray w8 32) (dq : DFrac), MsValid v →
    {{ (s ↦{dq} v ∗ b ↦ bs0 : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"PutBytes" #s))
        (Val #b))
    {{ RET #(); s ↦{dq} v ∗ b ↦ (array.mk 32 (ofU8 (bytesOfNat 32 (msNat v))) : GoArray w8 32) }}

/-! ### Jacobian points -/

/-- `ScalarBaseMultNonConst(k, result)` stores a representation of `k⋅G`. -/
def ScalarBaseMultContract : Prop :=
  ∀ (k r : Loc) (vk : secp256k1.v4.ModNScalar) (J0 : secp256k1.v4.JacobianPoint) (dq : DFrac),
    MsValid vk →
    {{ (k ↦{dq} vk ∗ r ↦ J0 : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.ScalarBaseMultNonConst [])) (Val #k)) (Val #r))
    {{ (J : secp256k1.v4.JacobianPoint), RET #(); k ↦{dq} vk ∗ r ↦ J ∗
        ⌜JacRep J (Point.smul (msNat vk) Point.generator)⌝ }}

/-- `ScalarMultNonConst(k, point, result)`, for an affine point on the curve,
stores a representation of `k⋅Q`. -/
def ScalarMultContract : Prop :=
  ∀ (k q r : Loc) (vk : secp256k1.v4.ModNScalar) (JQ J0 : secp256k1.v4.JacobianPoint)
    (x y : Nat) (dq dq' : DFrac),
    MsValid vk → JacRep JQ (.affine x y) → (Point.affine x y).OnCurve →
    {{ (k ↦{dq} vk ∗ q ↦{dq'} JQ ∗ r ↦ J0 : IProp GF) }}
      (App (App (App (Val #(functions secp256k1.v4.ScalarMultNonConst [])) (Val #k)) (Val #q))
        (Val #r))
    {{ (J : secp256k1.v4.JacobianPoint), RET #(); k ↦{dq} vk ∗ q ↦{dq'} JQ ∗ r ↦ J ∗
        ⌜JacRep J (Point.smul (msNat vk) (.affine x y))⌝ }}

/-- `AddNonConst(p1, p2, result)`, for two points on the curve, stores a
representation of their sum. -/
def AddNonConstContract : Prop :=
  ∀ (p₁ p₂ r : Loc) (J₁ J₂ J0 : secp256k1.v4.JacobianPoint) (P₁ P₂ : Point) (dq₁ dq₂ : DFrac),
    JacRep J₁ P₁ → JacRep J₂ P₂ → P₁.OnCurve → P₂.OnCurve →
    {{ (p₁ ↦{dq₁} J₁ ∗ p₂ ↦{dq₂} J₂ ∗ r ↦ J0 : IProp GF) }}
      (App (App (App (Val #(functions secp256k1.v4.AddNonConst [])) (Val #p₁)) (Val #p₂))
        (Val #r))
    {{ (J : secp256k1.v4.JacobianPoint), RET #(); p₁ ↦{dq₁} J₁ ∗ p₂ ↦{dq₂} J₂ ∗ r ↦ J ∗
        ⌜JacRep J (Point.add P₁ P₂)⌝ }}

/-! ### Public keys -/

/-- What `ParsePubKey` returns for the bytes `bytes`: an error that is not nil
when `parseSec1` rejects them, else a nil error and a fresh key representing
the parsed point. -/
noncomputable def parsedKey (key : Loc) (err : GoInterface) (bytes : List UInt8) : IProp GF :=
  match parseSec1 bytes with
  | none => iprop(⌜err ≠ interface.nil⌝)
  | some P => iprop(⌜err = interface.nil⌝ ∗ ∃ k : secp256k1.v4.PublicKey, key ↦ k ∗ ⌜PubKeyRep k P⌝)

/-- `ParsePubKey(b)` parses a SEC1 key exactly as `parseSec1` (compressed,
uncompressed or hybrid). -/
def ParsePubKeyContract : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac),
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val #(functions secp256k1.v4.ParsePubKey [])) (Val #s))
    {{ (key : Loc) (err : GoInterface), RET (PairV #key #err); s ↦*{dq} bs ∗
        parsedKey GF key err (toU8 bs) }}

end contracts

/-- The field and scalar operations the protocol proofs call, as contracts. -/
structure SecpArith [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics]
    [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
    [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] :
    Prop where
  /-- `FieldVal.SetInt` stores a small integer. -/
  fieldSetInt : FieldSetIntContract GF
  /-- `FieldVal.SetBytes` packs 32 bytes and reports `x ≥ p`. -/
  fieldSetBytes : FieldSetBytesContract GF
  /-- `FieldVal.IsZero` on a normalized value. -/
  fieldIsZero : FieldIsZeroContract GF
  /-- `FieldVal.Equals` on normalized values. -/
  fieldEquals : FieldEqualsContract GF
  /-- `FieldVal.IsGtOrEqPrimeMinusOrder` on a normalized value. -/
  fieldIsGtOrEqPrimeMinusOrder : FieldIsGtOrEqPrimeMinusOrderContract GF
  /-- `FieldVal.Normalize` for magnitude at most 32. -/
  fieldNormalize : FieldNormalizeContract GF
  /-- `FieldVal.SquareVal` for magnitude at most 8. -/
  fieldSquareVal : FieldSquareValContract GF
  /-- `FieldVal.Mul2` for magnitudes at most 8. -/
  fieldMul2 : FieldMul2Contract GF
  /-- `FieldVal.Add` for magnitudes summing to at most 32. -/
  fieldAdd : FieldAddContract GF
  /-- `ModNScalar.SetBytes` reduces modulo `n` and reports `x ≥ n`. -/
  scalarSetBytes : ScalarSetBytesContract GF
  /-- `ModNScalar.SetByteSlice` reduces modulo `n` and reports `x ≥ n`. -/
  scalarSetByteSlice : ScalarSetByteSliceContract GF
  /-- `ModNScalar.IsZero`. -/
  scalarIsZero : ScalarIsZeroContract GF
  /-- `ModNScalar.Mul2` multiplies modulo `n`. -/
  scalarMul2 : ScalarMul2Contract GF
  /-- `inverseCandidate`, the `math/big` helper of `ModNScalar.InverseValNonConst`,
  returns some 32 bytes (`InverseValNonConst` itself is proved,
  `wpInverseValNonConst`). -/
  inverseCandidate : InverseCandidateContract GF
  /-- `ModNScalar.PutBytes` writes 32 big-endian bytes. -/
  scalarPutBytes : ScalarPutBytesContract GF

/-- The group operations the protocol proofs call, as contracts. -/
structure SecpGroup [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics]
    [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
    [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] :
    Prop where
  /-- `ScalarBaseMultNonConst` computes `k⋅G`. -/
  scalarBaseMult : ScalarBaseMultContract GF
  /-- `ScalarMultNonConst` computes `k⋅Q`. -/
  scalarMult : ScalarMultContract GF
  /-- `AddNonConst` adds. -/
  addNonConst : AddNonConstContract GF

end TxscriptSecp
end Perennial
