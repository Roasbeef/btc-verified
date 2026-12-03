import Txscript.Crypto.Secp.Init
import Txscript.Crypto.Secp.Copy
import Txscript.Crypto.Secp.SchnorrArith

/-!
  # The precomputed byte-point table, from its body

  `scalarBaseMultNonConstFast` adds one entry of a table of 32 x 256 points
  per byte of the scalar. The dcrd fork computes the table on first use with
  `computeBytePoints` instead of decoding a compressed constant, and the
  translated code is proved here: entry `i` of window `w` is `i⋅256^(31-w)⋅G`
  in Go's affine form (normalized coordinates, `Z = 1`), and entry `0` of every
  window is `X = Y = 0`, `Z = 1`. The proof is relative to the contracts of
  `SecpArith`, `SecpSchnorrArith` and `SecpGroup`: `AddNonConst` adds points
  on the curve, and the field operations multiply, square, invert and
  normalize. Those operations are not proved here.

  Three functions build the table. `computeWindow` sets entry 1 of a window to
  its base point `B` and entry `i` to entry `i - 1` plus `B`, keeping the
  running sum in a local; `windowToAffine` converts entries 2 through 255 to
  affine form with one field inversion (the prefix products of their `Z`
  values, and one backward pass); `computeBytePoints` starts from
  `makeJacobianG` and gets the base of the next window as entry 255 plus `B`.
  The group facts are `smul_add`, `smul_one` and `smul_mul` of
  `BtcLean/Crypto/Secp256k1/GroupLaw.lean`, and the multiples are never the
  point at infinity because they are below the order of `G`
  (`smul_generator_eq_infinity_iff`).

  Checked claims:
  * `affine_of_zinv`, `jacRep_affine_inj`, `prodZ_succ`, `prodZ_isUnit`: the
    field arithmetic of the conversion to affine form.
  * `window_ne_infinity`: `i⋅(256^e⋅G)` is not the point at infinity when
    `i·256^e` is positive and below `n`.
  * `wpJacobianSet`: `JacobianPoint.Set` copies a point.
  * `wpToAffineZ`: `JacobianPoint.ToAffine` stores Go's affine form, `Z = 1`
    included.
  * `wpWindowToAffine`: `windowToAffine` stores Go's affine form of entries 2
    through 255 and leaves entries 0 and 1.
  * `wpComputeWindow`: `computeWindow(w, &B)` on a zero window stores
    `WindowRep`: entry `i` is `i⋅B`.
  * `wpComputeBytePoints`: `computeBytePoints(t)` on a zero table stores
    `TableRep`: window `w` is the window of `256^(31-w)⋅G`.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

/-- The conversion to affine form: with `zi·Z = 1`, `X·zi²` and `Y·zi²·zi` are
`x` and `y` modulo `p`, for `X ≡ x·Z²` and `Y ≡ y·Z³`. -/
theorem affine_of_zinv {x y X Y Z zi z2 z3 a b : Nat}
    (hX : (X : ZMod fieldPrime) = x * (Z : ZMod fieldPrime) ^ 2)
    (hY : (Y : ZMod fieldPrime) = y * (Z : ZMod fieldPrime) ^ 3)
    (hzi : (zi : ZMod fieldPrime) * Z = 1)
    (hz2 : (z2 : ZMod fieldPrime) = zi * zi) (ha : (a : ZMod fieldPrime) = X * z2)
    (hz3 : (z3 : ZMod fieldPrime) = z2 * zi) (hb : (b : ZMod fieldPrime) = Y * z3) :
    (a : ZMod fieldPrime) = x ∧ (b : ZMod fieldPrime) = y := by
  constructor
  · rw [ha, hz2, hX]
    linear_combination ((x : ZMod fieldPrime) *
      ((zi : ZMod fieldPrime) * (Z : ZMod fieldPrime) + 1)) * hzi
  · rw [hb, hz3, hz2, hY]
    linear_combination ((y : ZMod fieldPrime) *
      (((zi : ZMod fieldPrime) * (Z : ZMod fieldPrime)) ^ 2 +
      (zi : ZMod fieldPrime) * (Z : ZMod fieldPrime) + 1)) * hzi

/-- Two numbers congruent modulo `p`: the cast form of `x % p = y % p`. -/
theorem cast_of_mod {x y : Nat} (h : x % fieldPrime = y % fieldPrime) :
    (x : ZMod fieldPrime) = y :=
  (ZMod.natCast_eq_natCast_iff' x y fieldPrime).2 h

/-- A normalized value congruent to `x < p` is `x`. -/
theorem norm_eq_of_cast {v x : Nat} (hv : v < fieldPrime) (hx : x < fieldPrime)
    (h : (v : ZMod fieldPrime) = x) : v = x := by
  have := (ZMod.natCast_eq_natCast_iff' v x fieldPrime).1 h
  rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hx] at this

/-- A point on the curve other than the point at infinity is affine with reduced
coordinates. -/
theorem affine_of_onCurve {P : Point} (hP : P.OnCurve) (hne : P ≠ .infinity) :
    ∃ x y, P = .affine x y ∧ x < fieldPrime ∧ y < fieldPrime := by
  cases P with
  | infinity => exact absurd rfl hne
  | affine x y => exact ⟨x, y, rfl, hP.1, hP.2.1⟩

/-- `(k - 1)⋅P + P = k⋅P` for `k ≥ 1` and `P` on the curve. -/
theorem smul_pred_add {P : Point} (hP : P.OnCurve) {k : Nat} (hk : 1 ≤ k) :
    Point.add (Point.smul (k - 1) P) P = Point.smul k P := by
  conv_rhs => rw [show k = (k - 1) + 1 by omega]
  rw [Point.smul_add hP, Point.smul_one hP]

/-- `k⋅G` is not the point at infinity for `0 < k < n`. -/
theorem smul_generator_ne_infinity {k : Nat} (h0 : 0 < k) (hn : k < groupOrder) :
    Point.smul k Point.generator ≠ .infinity := by
  rw [Ne, Point.smul_generator_eq_infinity_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

/-- `i⋅(256^e⋅G) = (i·256^e)⋅G`. -/
theorem smul_window (i e : Nat) :
    Point.smul i (Point.smul (256 ^ e) Point.generator) =
      Point.smul (i * 256 ^ e) Point.generator :=
  (Point.smul_mul Point.generator_onCurve i (256 ^ e)).symm

/-- `i⋅(256^e⋅G)` is not the point at infinity for `1 ≤ i` and
`i·256^e < 256^32 - 2^130` (below `n`). -/
theorem window_ne_infinity {i e : Nat} (hi : 1 ≤ i) (hie : i * 256 ^ e < 256 ^ 32 - 2 ^ 130) :
    Point.smul i (Point.smul (256 ^ e) Point.generator) ≠ .infinity := by
  rw [smul_window]
  refine smul_generator_ne_infinity (Nat.mul_pos (by omega) (by positivity)) ?_
  refine lt_of_lt_of_le hie ?_
  unfold groupOrder; norm_num

section pure
variable [GooseExts]

/-- The product of the `Z` values of entries `2` through `j` of a window, in `𝔽ₚ`. -/
noncomputable def prodZ (vs : List secp256k1.v4.JacobianPoint) (j : Nat) : ZMod fieldPrime :=
  ∏ t ∈ Finset.Ico 2 (j + 1), ((fvNat (vs.getD t (zero_val _)).Z' : Nat) : ZMod fieldPrime)

/-- The empty product: `prodZ vs 1 = 1`. -/
theorem prodZ_one (vs : List secp256k1.v4.JacobianPoint) : prodZ vs 1 = 1 := by
  simp [prodZ]

/-- One more factor: `prodZ vs j = prodZ vs (j - 1) · Z_j` for `j ≥ 2`. -/
theorem prodZ_succ (vs : List secp256k1.v4.JacobianPoint) {j : Nat} (hj : 2 ≤ j) :
    prodZ vs j = prodZ vs (j - 1) *
      ((fvNat (vs.getD j (zero_val _)).Z' : Nat) : ZMod fieldPrime) := by
  unfold prodZ
  rw [show j + 1 = (j - 1 + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega),
    show j - 1 + 1 = j by omega]

/-- A window entry for the arithmetic of `windowToAffine`: normalized coordinates
representing an affine point with reduced coordinates. -/
def EntryJac (J : secp256k1.v4.JacobianPoint) : Prop :=
  ∃ x y, x < fieldPrime ∧ y < fieldPrime ∧ JacRep J (.affine x y)

/-- Go's affine form of a point: normalized coordinates, `Z = 1`, and `(X, Y)`
the affine coordinates of `P`. -/
def AffRep (J : secp256k1.v4.JacobianPoint) (P : Point) : Prop :=
  FvNorm J.X' ∧ FvNorm J.Y' ∧ FvNorm J.Z' ∧ fvNat J.Z' = 1 ∧
    P = .affine (fvNat J.X') (fvNat J.Y')

/-- The `Z` values of entries `2` through `j` are units, so is their product. -/
theorem prodZ_isUnit (vs : List secp256k1.v4.JacobianPoint)
    (hvs : ∀ i, 2 ≤ i → i < 256 → EntryJac (vs.getD i (zero_val _))) {j : Nat} (hj : j < 256) :
    IsUnit (prodZ vs j) := by
  unfold prodZ
  rw [IsUnit.prod_iff]
  intro t ht
  rw [Finset.mem_Ico] at ht
  obtain ⟨x, y, -, -, h⟩ := hvs t ht.1 (by omega)
  exact h.2.2.2.1

/-- A Jacobian point represents at most one affine point. -/
theorem jacRep_affine_inj {J : secp256k1.v4.JacobianPoint} {x y x' y' : Nat}
    (h : JacRep J (.affine x y)) (h' : JacRep J (.affine x' y')) (hx : x < fieldPrime)
    (hy : y < fieldPrime) (hx' : x' < fieldPrime) (hy' : y' < fieldPrime) : x = x' ∧ y = y' := by
  obtain ⟨-, -, -, hu, hX, hY⟩ := h
  obtain ⟨-, -, -, -, hX', hY'⟩ := h'
  have e1 : (x : ZMod fieldPrime) = x' := (hu.pow 2).mul_left_injective (hX.symm.trans hX')
  have e2 : (y : ZMod fieldPrime) = y' := (hu.pow 3).mul_left_injective (hY.symm.trans hY')
  exact ⟨norm_eq_of_cast hx hx' e1, norm_eq_of_cast hy hy' e2⟩

/-- An entry in Go's affine form represents its point. -/
theorem AffRep.jacRep {J : secp256k1.v4.JacobianPoint} {P : Point} (h : AffRep J P) :
    JacRep J P := by
  obtain ⟨hX, hY, hZ, hZ1, rfl⟩ := h
  refine ⟨hX, hY, hZ, ?_, ?_, ?_⟩ <;> simp [hZ1]

/-- Entry `0` of a window: `X = Y = 0` (zero limbs) and a normalized `Z = 1`,
which `AddNonConst` reads as the point at infinity. -/
def ZeroEntry (J : secp256k1.v4.JacobianPoint) : Prop :=
  J.X' = zero_val _ ∧ J.Y' = zero_val _ ∧ FvNorm J.Z' ∧ fvNat J.Z' = 1

/-- A window of the byte-point table for the base point `P`: 256 entries, entry
`0` as `ZeroEntry`, and entry `i` the point `i⋅P` in Go's affine form. -/
def WindowRep (ws : List secp256k1.v4.JacobianPoint) (P : Point) : Prop :=
  ws.length = 256 ∧ ZeroEntry (ws.getD 0 (zero_val _)) ∧
    ∀ i, 1 ≤ i → i < 256 → AffRep (ws.getD i (zero_val _)) (Point.smul i P)

/-- A representation with `Z = 1` of an affine point with reduced coordinates is
Go's affine form of it. -/
theorem affRep_of_jacRep {J : secp256k1.v4.JacobianPoint} {x y : Nat}
    (h : JacRep J (.affine x y)) (hz : fvNat J.Z' = 1) (hx : x < fieldPrime)
    (hy : y < fieldPrime) : AffRep J (.affine x y) := by
  obtain ⟨hX, hY, hZ, -, hXe, hYe⟩ := h
  rw [hz, Nat.cast_one, one_pow, mul_one] at hXe hYe
  exact ⟨hX, hY, hZ, hz, by rw [norm_eq_of_cast hX.2 hx hXe, norm_eq_of_cast hY.2 hy hYe]⟩

end pure

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

omit [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- `p.Set(o)` copies the point at `o` into `p`, field by field, and leaves `o`
unchanged. -/
theorem wpJacobianSet (p o : Loc) (J0 J : secp256k1.v4.JacobianPoint) (dq : DFrac) :
    {{ (p ↦ J0 ∗ o ↦{dq} J : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.JacobianPoint.ty) go!"Set" #p))
        (Val #o))
    {{ RET #(); p ↦ J ∗ o ↦{dq} J }} := by
  wp_start as ⟨Hp, Ho⟩
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ Hp
  ihave %Hon := typedPointsto_not_null _ _ _ $$ Ho
  iStructNamedPrefix Hp "P"
  iStructNamedPrefix Ho "O"
  try wp_auto
  wp_apply (wpFieldSet _ _ _ J.X' dq) $$ [$PX $OX] as ⟨PX, OX⟩
  try wp_auto
  wp_apply (wpFieldSet _ _ _ J.Y' dq) $$ [$PY $OY] as ⟨PY, OY⟩
  try wp_auto
  wp_apply (wpFieldSet _ _ _ J.Z' dq) $$ [$PZ $OZ] as ⟨PZ, OZ⟩
  try wp_auto
  iapply HΦ
  isplitl [PX PY PZ]
  · iapply typedPointsto_combine _ _ _ Hpn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · iapply typedPointsto_combine _ _ _ Hon
    simp only [TypedPointsto.typedPointstoDef]
    iframe

/-- With the field contracts, `windowToAffine(w)` on a window whose entries 2
through 255 each represent an affine point with reduced coordinates stores,
for each of those entries, Go's affine form of the point it represented, and
leaves entries 0 and 1 unchanged. -/
theorem wpWindowToAffine (A : SecpArith GF) (B : SecpSchnorrArith GF)
    [FuncUnfold secp256k1.v4.windowToAffine [] secp256k1.v4.windowToAffine.impl]
    (w : Loc) (vs : List secp256k1.v4.JacobianPoint) (hlen : vs.length = 256)
    (hvs : ∀ i, 2 ≤ i → i < 256 → EntryJac (vs.getD i (zero_val _))) :
    {{ (w ↦ (array.mk 256 vs : GoArray secp256k1.v4.JacobianPoint 256) : IProp GF) }}
      (App (Val #(functions secp256k1.v4.windowToAffine [])) (Val #w))
    {{ RET #(); ∃ ws : List secp256k1.v4.JacobianPoint,
        w ↦ (array.mk 256 ws : GoArray secp256k1.v4.JacobianPoint 256) ∗
        ⌜ws.length = 256 ∧ ws.getD 0 (zero_val _) = vs.getD 0 (zero_val _) ∧
          ws.getD 1 (zero_val _) = vs.getD 1 (zero_val _) ∧
          ∀ j, 2 ≤ j → j < 256 → ∀ x y, x < fieldPrime → y < fieldPrime →
            JacRep (vs.getD j (zero_val _)) (.affine x y) →
            AffRep (ws.getD j (zero_val _)) (.affine x y)⌝ }} := by
  wp_start as Hw
  ihave %Hwn := typedPointsto_not_null _ _ _ $$ Hw
  wp_auto
  wp_apply (A.fieldSetInt acc_ptr _ (W16 1)) $$ [$acc] as %a0 ⟨acc, %Ha0⟩
  try wp_auto
  ihave IH : iprop(∃ (k : w64) (a : secp256k1.v4.FieldVal) (pl : List secp256k1.v4.FieldVal),
      "i" ∷ i_ptr ↦ k ∗ "acc" ∷ acc_ptr ↦ a ∗
      "pre" ∷ prefix_ptr ↦ (array.mk 256 pl : GoArray secp256k1.v4.FieldVal 256) ∗
      "%Hk" ∷ ⌜2 ≤ sint.Z k ∧ sint.Z k ≤ 256 ∧ pl.length = 256 ∧ FvMag 2 a ∧
        ((fvNat a : Nat) : ZMod fieldPrime) = prodZ vs ((sint.Z k).toNat - 1) ∧
        ∀ j, 1 ≤ j → j + 1 < (sint.Z k).toNat → FvMag 2 (pl.getD j (zero_val _)) ∧
          ((fvNat (pl.getD j (zero_val _)) : Nat) : ZMod fieldPrime) = prodZ vs j⌝)
      $$ [i acc «prefix»]
  · iexists (W64 2), a0, (zero_val (GoArray secp256k1.v4.FieldVal 256)).arr
    iframe
    ipureintro
    have hz : (zero_val (GoArray secp256k1.v4.FieldVal 256)).arr =
        List.replicate 256 (zero_val secp256k1.v4.FieldVal) := rfl
    refine ⟨by decide, by decide, by rw [hz, List.length_replicate],
      fvMag_mono (by norm_num) (fvNorm_mag Ha0.1), ?_, ?_⟩
    · rw [show (sint.Z (W64 2)).toNat - 1 = 1 by decide, prodZ_one, Ha0.2]; rfl
    · intro j hj1 hj2
      have : (sint.Z (W64 2)).toNat = 2 := by decide
      omega
  wp_for IH
  obtain ⟨Hk2, Hk256, Hpl, Ham, Hav, Hpre⟩ := Hk
  wp_if_destruct
  · have hk : sint.Z k < 256 := by word
    have hidx : 0 ≤ sint.Z (k - W64 1) ∧ sint.Z (k - W64 1) < 256 := by constructor <;> word
    have hj : (sint.Z (k - W64 1)).toNat = (sint.Z k).toNat - 1 := by word
    obtain ⟨o, Ho⟩ : ∃ o, pl[(sint.Z (k - W64 1)).toNat]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by rw [Hpl]; omega)⟩
    icases array_acc (V := secp256k1.v4.FieldVal) _ (sint.Z (k - W64 1)) (DFrac.own 1) 256 _ o
      hidx.1 Ho $$ pre with ⟨Hpo, Hpclose⟩
    simp only [hidx, _root_.and_self, ↓reduceIte]
    try wp_auto
    wp_apply (wpFieldSet _ acc_ptr o a (DFrac.own 1)) $$ [$Hpo $acc] as ⟨Hpo, acc⟩
    ihave pre := Hpclose $$ %a Hpo
    try wp_auto
    have hidx2 : 0 ≤ sint.Z k ∧ sint.Z k < 256 := ⟨by omega, hk⟩
    obtain ⟨J, HJ⟩ : ∃ J, vs[(sint.Z k).toNat]? = some J :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen]; omega)⟩
    have hJd : vs.getD (sint.Z k).toNat (zero_val _) = J := by
      rw [List.getD_eq_getElem?_getD, HJ, Option.getD_some]
    obtain ⟨xk, yk, -, -, hJrep⟩ := hvs (sint.Z k).toNat (by omega) (by omega)
    rw [hJd] at hJrep
    icases array_acc (V := secp256k1.v4.JacobianPoint) w (sint.Z k) (DFrac.own 1) 256 _ J
      hidx2.1 HJ $$ Hw with ⟨HJp, HJclose⟩
    ihave %HJn := typedPointsto_not_null _ _ _ $$ HJp
    iStructNamedPrefix HJp "J"
    simp only [hidx2, _root_.and_self, ↓reduceIte]
    try wp_auto
    wp_apply (B.fieldMul acc_ptr _ a J.Z' (DFrac.own 1) (fvMag_mono (by norm_num) Ham)
      (fvMag_mono (by norm_num) (fvNorm_mag hJrep.2.2.1))) $$ [$acc $JZ] as %a' ⟨acc, JZ, %Ha'⟩
    ihave HJp : arrayIndexRef secp256k1.v4.JacobianPoint (sint.Z k) w ↦ J $$ [JX JY JZ]
    · iapply typedPointsto_combine _ _ _ HJn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hw := HJclose $$ %J HJp
    rw [list_set_getElem?_self vs _ J HJ]
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, a', pl.set (sint.Z (k - W64 1)).toNat a
    iframe
    ipureintro
    have hk1 : (sint.Z (k + W64 1)).toNat = (sint.Z k).toNat + 1 := by word
    have hmod : ((fvNat a' : Nat) : ZMod fieldPrime) =
        ((fvNat a : Nat) : ZMod fieldPrime) * ((fvNat J.Z' : Nat) : ZMod fieldPrime) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact Ha'.2
    refine ⟨by word, by word, by rw [List.length_set, Hpl], Ha'.1, ?_, ?_⟩
    · rw [hk1, Nat.add_sub_cancel, prodZ_succ vs (by omega), hJd, hmod, Hav]
    · intro j hj1 hj2
      rw [hk1] at hj2
      by_cases hjk : j = (sint.Z (k - W64 1)).toNat
      · subst hjk
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [Hpl]; omega),
          Option.getD_some, hj]
        exact ⟨Ham, Hav⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk),
          ← List.getD_eq_getElem?_getD]
        exact Hpre j hj1 (by omega)
  · have hk : sint.Z k = 256 := by word
    have hkn : (sint.Z k).toNat = 256 := by omega
    rw [hkn] at Hav Hpre
    try wp_auto
    wp_apply (wpFieldSet inv_ptr acc_ptr _ a (DFrac.own 1)) $$ [$inv $acc] as ⟨inv, acc⟩
    wp_apply (B.fieldInverse inv_ptr a (fvMag_mono (by norm_num) Ham)) $$ [$inv] as %iv ⟨inv, %Hiv⟩
    try wp_auto
    have hu255 := prodZ_isUnit vs hvs (j := 255) (by norm_num)
    ihave IH2 : iprop(∃ (k : w64) (iv : secp256k1.v4.FieldVal)
        (ws : List secp256k1.v4.JacobianPoint),
        "i" ∷ i_ptr ↦ k ∗ "inv" ∷ inv_ptr ↦ iv ∗
        "Hw" ∷ w ↦ (array.mk 256 ws : GoArray secp256k1.v4.JacobianPoint 256) ∗
        "%Hk" ∷ ⌜1 ≤ sint.Z k ∧ sint.Z k ≤ 255 ∧ ws.length = 256 ∧ FvMag 2 iv ∧
          ((fvNat iv : Nat) : ZMod fieldPrime) * prodZ vs (sint.Z k).toNat = 1 ∧
          (∀ j, j ≤ (sint.Z k).toNat → ws.getD j (zero_val _) = vs.getD j (zero_val _)) ∧
          ∀ j, (sint.Z k).toNat < j → j < 256 → ∀ x y, x < fieldPrime → y < fieldPrime →
            JacRep (vs.getD j (zero_val _)) (.affine x y) →
            AffRep (ws.getD j (zero_val _)) (.affine x y)⌝)
        $$ [i inv Hw]
    · iexists (W64 255), iv, vs
      iframe
      ipureintro
      refine ⟨by decide, by decide, hlen, Hiv.1, ?_, fun j _ => rfl, ?_⟩
      · rw [show (sint.Z (W64 255)).toNat = 255 by decide, cast_of_mod Hiv.2]
        push_cast
        rw [← Hav]
        have hu : ((fvNat a : Nat) : ZMod fieldPrime) ≠ 0 := by rw [Hav]; exact hu255.ne_zero
        rw [← pow_succ, show fieldPrime - 2 + 1 = fieldPrime - 1 by decide]
        exact ZMod.pow_card_sub_one_eq_one hu
      · intro j hj1 hj2
        have : (sint.Z (W64 255)).toNat = 255 := by decide
        omega
    wp_for IH2
    obtain ⟨Hk1, Hk255, Hws, Hivm, Hivv, Hlow, Hhigh⟩ := Hk
    wp_if_destruct
    · have hk2 : 2 ≤ sint.Z k := by word
      have hidx : 0 ≤ sint.Z (k - W64 1) ∧ sint.Z (k - W64 1) < 256 := by constructor <;> word
      have hj : (sint.Z (k - W64 1)).toNat = (sint.Z k).toNat - 1 := by word
      obtain ⟨o, Ho⟩ : ∃ o, pl[(sint.Z (k - W64 1)).toNat]? = some o :=
        ⟨_, List.getElem?_eq_getElem (by rw [Hpl]; omega)⟩
      have hod : pl.getD ((sint.Z k).toNat - 1) (zero_val _) = o := by
        rw [← hj, List.getD_eq_getElem?_getD, Ho, Option.getD_some]
      obtain ⟨Hom, Hov⟩ := Hpre ((sint.Z k).toNat - 1) (by omega) (by omega)
      rw [hod] at Hom Hov
      icases array_acc (V := secp256k1.v4.FieldVal) _ (sint.Z (k - W64 1)) (DFrac.own 1) 256 _ o
        hidx.1 Ho $$ pre with ⟨Hpo, Hpclose⟩
      simp only [hidx, _root_.and_self, ↓reduceIte]
      try wp_auto
      wp_apply (A.fieldMul2 zInv_ptr inv_ptr _ _ iv o (DFrac.own 1) (DFrac.own 1)
        (fvMag_mono (by norm_num) Hivm) (fvMag_mono (by norm_num) Hom))
        $$ [$zInv $inv $Hpo] as %zi ⟨zInv, inv, Hpo, %Hzi⟩
      ihave pre := Hpclose $$ %o Hpo
      rw [list_set_getElem?_self pl _ o Ho]
      try wp_auto
      have hidx2 : 0 ≤ sint.Z k ∧ sint.Z k < 256 := ⟨by omega, by omega⟩
      obtain ⟨J, HJ⟩ : ∃ J, ws[(sint.Z k).toNat]? = some J :=
        ⟨_, List.getElem?_eq_getElem (by rw [Hws]; omega)⟩
      have hJd : ws.getD (sint.Z k).toNat (zero_val _) = J := by
        rw [List.getD_eq_getElem?_getD, HJ, Option.getD_some]
      have hJv : vs.getD (sint.Z k).toNat (zero_val _) = J := by
        rw [← Hlow _ le_rfl, hJd]
      obtain ⟨xk, yk, hxk, hyk, hJrep⟩ := hvs (sint.Z k).toNat (by omega) (by omega)
      rw [hJv] at hJrep
      have hJrep' := hJrep
      obtain ⟨hJX, hJY, hJZ, hJu, hJXe, hJYe⟩ := hJrep
      icases array_acc (V := secp256k1.v4.JacobianPoint) w (sint.Z k) (DFrac.own 1) 256 _ J
        hidx2.1 HJ $$ Hw with ⟨HJp, HJclose⟩
      ihave %HJn := typedPointsto_not_null _ _ _ $$ HJp
      iStructNamedPrefix HJp "J"
      simp only [hidx2, _root_.and_self, ↓reduceIte]
      try wp_auto
      wp_apply (B.fieldMul inv_ptr _ iv J.Z' (DFrac.own 1) (fvMag_mono (by norm_num) Hivm)
        (fvMag_mono (by norm_num) (fvNorm_mag hJZ))) $$ [$inv $JZ] as %iv' ⟨inv, JZ, %Hiv'⟩
      try wp_auto
      wp_apply (A.fieldSquareVal zInv2_ptr zInv_ptr _ zi (DFrac.own 1)
        (fvMag_mono (by norm_num) Hzi.1)) $$ [$zInv2 $zInv] as %z2 ⟨zInv2, zInv, %Hz2⟩
      try wp_auto
      simp only [hidx2, _root_.and_self, ↓reduceIte]
      try wp_auto
      wp_apply (B.fieldMul _ zInv2_ptr J.X' z2 (DFrac.own 1)
        (fvMag_mono (by norm_num) (fvNorm_mag hJX)) (fvMag_mono (by norm_num) Hz2.1))
        $$ [$JX $zInv2] as %xa ⟨JX, zInv2, %Hxa⟩
      wp_apply (A.fieldNormalize _ xa (fvMag_mono (by norm_num) Hxa.1)) $$ [$JX] as %xn ⟨JX, %Hxn⟩
      try wp_auto
      wp_apply (B.fieldMul zInv2_ptr zInv_ptr z2 zi (DFrac.own 1) (fvMag_mono (by norm_num) Hz2.1)
        (fvMag_mono (by norm_num) Hzi.1)) $$ [$zInv2 $zInv] as %z3 ⟨zInv2, zInv, %Hz3⟩
      try wp_auto
      wp_apply (B.fieldMul _ zInv2_ptr J.Y' z3 (DFrac.own 1)
        (fvMag_mono (by norm_num) (fvNorm_mag hJY)) (fvMag_mono (by norm_num) Hz3.1))
        $$ [$JY $zInv2] as %ya ⟨JY, zInv2, %Hya⟩
      wp_apply (A.fieldNormalize _ ya (fvMag_mono (by norm_num) Hya.1)) $$ [$JY] as %yn ⟨JY, %Hyn⟩
      try wp_auto
      wp_apply (A.fieldSetInt _ J.Z' (W16 1)) $$ [$JZ] as %z1 ⟨JZ, %Hz1⟩
      try wp_auto
      ihave HJp : arrayIndexRef secp256k1.v4.JacobianPoint (sint.Z k) w ↦
          secp256k1.v4.JacobianPoint.mk xn yn z1 $$ [JX JY JZ]
      · iapply typedPointsto_combine _ _ _ HJn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hw := HJclose $$ %_ HJp
      wp_for_post
      iframe
      iexists k - W64 1, iv', ws.set (sint.Z k).toNat (secp256k1.v4.JacobianPoint.mk xn yn z1)
      iframe
      ipureintro
      have hsucc := prodZ_succ vs (j := (sint.Z k).toNat) (by omega)
      rw [hJv] at hsucc
      have hzinv : ((fvNat zi : Nat) : ZMod fieldPrime) *
          ((fvNat J.Z' : Nat) : ZMod fieldPrime) = 1 := by
        rw [cast_of_mod Hzi.2]
        push_cast
        rw [Hov, ← Hivv, hsucc]
        ring
      have hcoords := affine_of_zinv hJXe hJYe hzinv
        (by rw [cast_of_mod Hz2.2]; push_cast; ring) (by rw [cast_of_mod Hxa.2]; push_cast; ring)
        (by rw [cast_of_mod Hz3.2]; push_cast; ring) (by rw [cast_of_mod Hya.2]; push_cast; ring)
      have hxn : fvNat xn = xk := by
        rw [Hxn.2]
        exact (Nat.mod_eq_of_lt hxk) ▸ (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcoords.1
      have hyn : fvNat yn = yk := by
        rw [Hyn.2]
        exact (Nat.mod_eq_of_lt hyk) ▸ (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcoords.2
      refine ⟨by word, by word, by rw [List.length_set, Hws], Hiv'.1, ?_, ?_, ?_⟩
      · rw [hj, cast_of_mod Hiv'.2]
        push_cast
        rw [← Hivv, hsucc]
        ring
      · intro j hjk
        rw [hj] at hjk
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getD_eq_getElem?_getD]
        exact Hlow j (by omega)
      · intro j hj1 hj2 x y hx hy hJ
        rw [hj] at hj1
        by_cases hjk : j = (sint.Z k).toNat
        · subst hjk
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [Hws]; omega),
            Option.getD_some]
          rw [hJv] at hJ
          obtain ⟨rfl, rfl⟩ := jacRep_affine_inj hJ hJrep' hx hy hxk hyk
          refine ⟨Hxn.1, Hyn.1, Hz1.1, by rw [Hz1.2]; rfl, by rw [hxn, hyn]⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk),
            ← List.getD_eq_getElem?_getD]
          exact Hhigh j (by omega) hj2 x y hx hy hJ
    · have hk1 : sint.Z k = 1 := by word
      have hk1n : (sint.Z k).toNat = 1 := by omega
      rw [hk1n] at Hlow Hhigh
      try wp_auto
      iapply HΦ
      iexists ws
      iframe
      ipureintro
      exact ⟨Hws, Hlow 0 (by omega), Hlow 1 le_rfl, fun j hj1 hj2 => Hhigh j (by omega) hj2⟩

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- The field points-to of a Jacobian point at a non-null address give back the
point's, at any fraction. -/
theorem jac_combine_dq (p : Loc) (J : secp256k1.v4.JacobianPoint) (dq : DFrac) (h : p ≠ null) :
    (structFieldRef secp256k1.v4.JacobianPoint go!"X" p ↦{dq} J.X' ∗
      structFieldRef secp256k1.v4.JacobianPoint go!"Y" p ↦{dq} J.Y' ∗
      structFieldRef secp256k1.v4.JacobianPoint go!"Z" p ↦{dq} J.Z' : IProp GF) ⊢ p ↦{dq} J := by
  iintro ⟨HX, HY, HZ⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- With the field and group contracts, `computeWindow(w, b)` on a zero window,
with `b` holding Go's affine form of a point `P` on the curve none of whose
multiples `1⋅P` to `255⋅P` is the point at infinity, stores a window for `P`
(`WindowRep`: entry 0 as `ZeroEntry`, entry `i` Go's affine form of `i⋅P`) and
leaves `b` unchanged. -/
theorem wpComputeWindow (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    [FuncUnfold secp256k1.v4.computeWindow [] secp256k1.v4.computeWindow.impl]
    [FuncUnfold secp256k1.v4.windowToAffine [] secp256k1.v4.windowToAffine.impl]
    (w b : Loc) (Jb : secp256k1.v4.JacobianPoint) (P : Point) (dq : DFrac)
    (hb : AffRep Jb P) (hP : P.OnCurve)
    (hne : ∀ i, 1 ≤ i → i < 256 → Point.smul i P ≠ .infinity) :
    {{ (w ↦ (array.mk 256 (List.replicate 256 (zero_val _)) :
          GoArray secp256k1.v4.JacobianPoint 256) ∗ b ↦{dq} Jb : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.computeWindow [])) (Val #w)) (Val #b))
    {{ RET #(); ∃ ws : List secp256k1.v4.JacobianPoint,
        w ↦ (array.mk 256 ws : GoArray secp256k1.v4.JacobianPoint 256) ∗ b ↦{dq} Jb ∗
        ⌜WindowRep ws P⌝ }} := by
  wp_start as ⟨Hw, Hb⟩
  ihave %Hbn := typedPointsto_not_null _ _ _ $$ Hb
  wp_auto
  have hz0 : (List.replicate 256 (zero_val secp256k1.v4.JacobianPoint))[(sint.Z (W64 0)).toNat]? =
      some (zero_val _) := by
    rw [show (sint.Z (W64 0)).toNat = 0 by decide, List.getElem?_replicate_of_lt (by norm_num)]
  icases array_acc (V := secp256k1.v4.JacobianPoint) w (sint.Z (W64 0)) (DFrac.own 1) 256
    (array.mk 256 (List.replicate 256 (zero_val _))) _ (by decide) hz0 $$ Hw with ⟨H0, H0close⟩
  ihave %H0n := typedPointsto_not_null _ _ _ $$ H0
  iStructNamedPrefix H0 "E"
  wp_apply (A.fieldSetInt _ _ (W16 1)) $$ [$EZ] as %z1 ⟨EZ, %Hz1⟩
  ihave H0 := jac_combine_dq _ (secp256k1.v4.JacobianPoint.mk (zero_val _) (zero_val _) z1)
    (DFrac.own 1) H0n $$ [EX EY EZ]
  · iframe
  ihave Hw := H0close $$ %_ H0
  try wp_auto
  -- Entry 1 is the base point.
  have hl1 : ((List.replicate 256 (zero_val secp256k1.v4.JacobianPoint)).set (sint.Z (W64 0)).toNat
      (secp256k1.v4.JacobianPoint.mk (zero_val _) (zero_val _) z1))[(sint.Z (W64 1)).toNat]? =
      some (zero_val _) := by
    rw [show (sint.Z (W64 0)).toNat = 0 by decide, show (sint.Z (W64 1)).toNat = 1 by decide,
      List.getElem?_set_ne (by norm_num), List.getElem?_replicate_of_lt (by norm_num)]
  icases array_acc (V := secp256k1.v4.JacobianPoint) w (sint.Z (W64 1)) (DFrac.own 1) 256
    (array.mk 256 ((List.replicate 256 (zero_val secp256k1.v4.JacobianPoint)).set
      (sint.Z (W64 0)).toNat (secp256k1.v4.JacobianPoint.mk (zero_val _) (zero_val _) z1))) _
    (by decide) hl1 $$ Hw with ⟨H1, H1close⟩
  wp_apply (wpJacobianSet _ b _ Jb dq) $$ [$H1 $Hb] as ⟨H1, Hb⟩
  ihave Hw := H1close $$ %_ H1
  try wp_auto
  wp_apply (wpJacobianSet acc_ptr b _ Jb dq) $$ [$acc $Hb] as ⟨acc, Hb⟩
  try wp_auto
  generalize hL : ((List.replicate 256 (zero_val secp256k1.v4.JacobianPoint)).set
      (sint.Z (W64 0)).toNat (secp256k1.v4.JacobianPoint.mk (zero_val _) (zero_val _) z1)).set
      (sint.Z (W64 1)).toNat Jb = L
  have hLlen : L.length = 256 := by
    rw [← hL, List.length_set, List.length_set, List.length_replicate]
  have hL0 : L.getD 0 (zero_val _) =
      secp256k1.v4.JacobianPoint.mk (zero_val _) (zero_val _) z1 := by
    rw [← hL, show (sint.Z (W64 0)).toNat = 0 by decide, show (sint.Z (W64 1)).toNat = 1 by decide,
      List.getD_eq_getElem?_getD, List.getElem?_set_ne (by norm_num),
      List.getElem?_set_self (by simp only [List.length_replicate]; norm_num),
      Option.getD_some]
  have hL1 : L.getD 1 (zero_val _) = Jb := by
    rw [← hL, show (sint.Z (W64 1)).toNat = 1 by decide, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by simp only [List.length_set, List.length_replicate]; norm_num),
      Option.getD_some]
  ihave IH : iprop(∃ (k : w64) (ja : secp256k1.v4.JacobianPoint)
      (ws : List secp256k1.v4.JacobianPoint),
      "i" ∷ i_ptr ↦ k ∗ "acc" ∷ acc_ptr ↦ ja ∗
      "Hw" ∷ w ↦ (array.mk 256 ws : GoArray secp256k1.v4.JacobianPoint 256) ∗
      "%Hk" ∷ ⌜2 ≤ sint.Z k ∧ sint.Z k ≤ 256 ∧ ws.length = 256 ∧
        ws.getD 0 (zero_val _) = L.getD 0 (zero_val _) ∧ ws.getD 1 (zero_val _) = Jb ∧
        JacRep ja (Point.smul ((sint.Z k).toNat - 1) P) ∧
        ∀ j, 2 ≤ j → j < (sint.Z k).toNat → JacRep (ws.getD j (zero_val _)) (Point.smul j P)⌝)
      $$ [i acc Hw]
  · iexists (W64 2), Jb, L
    iframe
    ipureintro
    refine ⟨by decide, by decide, hLlen, rfl, hL1, ?_, ?_⟩
    · rw [show (sint.Z (W64 2)).toNat - 1 = 1 by decide, Point.smul_one hP]
      exact hb.jacRep
    · intro j hj1 hj2
      have : (sint.Z (W64 2)).toNat = 2 := by decide
      omega
  wp_for IH
  obtain ⟨Hk2, Hk256, Hws, Hws0, Hws1, Hja, Hlow⟩ := Hk
  wp_if_destruct
  · have h256 : sint.Z (W64 256) = 256 := by decide
    have hk : sint.Z k < 256 := h256 ▸ Hif
    have hidx : 0 ≤ sint.Z k ∧ sint.Z k < 256 := ⟨by omega, hk⟩
    obtain ⟨J, HJ⟩ : ∃ J, ws[(sint.Z k).toNat]? = some J :=
      ⟨_, List.getElem?_eq_getElem (by rw [Hws]; omega)⟩
    icases array_acc (V := secp256k1.v4.JacobianPoint) w (sint.Z k) (DFrac.own 1) 256 _ J
      hidx.1 HJ $$ Hw with ⟨He, Heclose⟩
    simp only [hidx, _root_.and_self, ↓reduceIte]
    try wp_auto
    wp_apply (G.addNonConst acc_ptr b _ ja Jb J (Point.smul ((sint.Z k).toNat - 1) P) P
      (DFrac.own 1) dq Hja hb.jacRep (Point.smul_onCurve hP _) hP) $$ [$acc $Hb $He]
      as %J' ⟨acc, Hb, He, %HJ'⟩
    try wp_auto
    simp only [hidx, _root_.and_self, ↓reduceIte]
    try wp_auto
    wp_apply (wpJacobianSet acc_ptr _ ja J' (DFrac.own 1)) $$ [$acc $He] as ⟨acc, He⟩
    ihave Hw := Heclose $$ %_ He
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, J', ws.set (sint.Z k).toNat J'
    iframe
    ipureintro
    have hk1 : (sint.Z (k + W64 1)).toNat = (sint.Z k).toNat + 1 := by word
    rw [smul_pred_add hP (by omega)] at HJ'
    refine ⟨by word, by word, by rw [List.length_set, Hws], ?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
        ← List.getD_eq_getElem?_getD, Hws0]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
        ← List.getD_eq_getElem?_getD, Hws1]
    · rw [hk1, Nat.add_sub_cancel]; exact HJ'
    · intro j hj1 hj2
      rw [hk1] at hj2
      by_cases hjk : j = (sint.Z k).toNat
      · subst hjk
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [Hws]; omega),
          Option.getD_some]
        exact HJ'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk),
          ← List.getD_eq_getElem?_getD]
        exact Hlow j hj1 (by omega)
  · have h256 : sint.Z (W64 256) = 256 := by decide
    have hk : sint.Z k = 256 := le_antisymm Hk256 (not_lt.1 (h256 ▸ Hif))
    have hkn : (sint.Z k).toNat = 256 := by omega
    rw [hkn] at Hlow
    try wp_auto
    have hvs : ∀ i, 2 ≤ i → i < 256 → EntryJac (ws.getD i (zero_val _)) := by
      intro i hi1 hi2
      obtain ⟨x, y, hxy, hx, hy⟩ :=
        affine_of_onCurve (Point.smul_onCurve hP i) (hne i (by omega) hi2)
      exact ⟨x, y, hx, hy, hxy ▸ Hlow i hi1 hi2⟩
    wp_apply (wpWindowToAffine A B w ws Hws hvs) $$ [$Hw] as ⟨%ws', Hw, %Hws'⟩
    obtain ⟨Hl', H0', H1', Hrest⟩ := Hws'
    try wp_auto
    iapply HΦ
    iexists ws'
    iframe
    ipureintro
    refine ⟨Hl', ?_, ?_⟩
    · rw [H0', Hws0, hL0]
      exact ⟨rfl, rfl, Hz1.1, by rw [Hz1.2]; rfl⟩
    · intro i hi1 hi2
      by_cases hi : i = 1
      · subst hi
        rw [H1', Hws1, Point.smul_one hP]
        exact hb
      · obtain ⟨x, y, hxy, hx, hy⟩ :=
          affine_of_onCurve (Point.smul_onCurve hP i) (hne i hi1 hi2)
        rw [hxy]
        exact Hrest i (by omega) hi2 x y hx hy (hxy ▸ Hlow i (by omega) hi2)

/-- With the field contracts, `p.ToAffine()` on a representation of an affine
point with reduced coordinates stores Go's affine form of it. -/
theorem wpToAffineZ (A : SecpArith GF) (B : SecpSchnorrArith GF)
    (p : Loc) (J : secp256k1.v4.JacobianPoint) (x y : Nat) (hJ : JacRep J (.affine x y))
    (hx : x < fieldPrime) (hy : y < fieldPrime) :
    {{ (p ↦ J : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.JacobianPoint.ty) go!"ToAffine"
        #p)) (Val #()))
    {{ (J' : secp256k1.v4.JacobianPoint), RET #(); p ↦ J' ∗ ⌜AffRep J' (.affine x y)⌝ }} := by
  wp_start as Hp
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  obtain ⟨hXn, hYn, hZn, hu, hXe, hYe⟩ := hJ
  try wp_auto
  wp_apply (wpFieldSet zInv_ptr _ _ J.Z' (DFrac.own 1)) $$ [$zInv $Z] as ⟨zInv, Z⟩
  wp_apply (B.fieldInverse zInv_ptr J.Z' (fvMag_mono (by norm_num) (fvNorm_mag hZn)))
    $$ [$zInv] as %zi ⟨zInv, %Hzi⟩
  try wp_auto
  wp_apply (A.fieldSquareVal tempZ_ptr zInv_ptr _ zi (DFrac.own 1)
    (fvMag_mono (by norm_num) Hzi.1)) $$ [$tempZ $zInv] as %t ⟨tempZ, zInv, %Ht⟩
  try wp_auto
  wp_apply (B.fieldMul _ tempZ_ptr J.X' t (DFrac.own 1)
    (fvMag_mono (by norm_num) (fvNorm_mag hXn)) (fvMag_mono (by norm_num) Ht.1))
    $$ [$X $tempZ] as %a ⟨X, tempZ, %Ha⟩
  try wp_auto
  wp_apply (B.fieldMul tempZ_ptr zInv_ptr t zi (DFrac.own 1) (fvMag_mono (by norm_num) Ht.1)
    (fvMag_mono (by norm_num) Hzi.1)) $$ [$tempZ $zInv] as %t' ⟨tempZ, zInv, %Ht'⟩
  wp_apply (B.fieldMul _ tempZ_ptr J.Y' t' (DFrac.own 1)
    (fvMag_mono (by norm_num) (fvNorm_mag hYn)) (fvMag_mono (by norm_num) Ht'.1))
    $$ [$Y $tempZ] as %b ⟨Y, tempZ, %Hb⟩
  try wp_auto
  wp_apply (A.fieldSetInt _ J.Z' (W16 1)) $$ [$Z] as %z ⟨Z, %Hz⟩
  try wp_auto
  wp_apply (A.fieldNormalize _ a (fvMag_mono (by norm_num) Ha.1)) $$ [$X] as %a' ⟨X, %Ha'⟩
  try wp_auto
  wp_apply (A.fieldNormalize _ b (fvMag_mono (by norm_num) Hb.1)) $$ [$Y] as %b' ⟨Y, %Hb'⟩
  try wp_auto
  have hz0 : ((fvNat J.Z' : Nat) : ZMod fieldPrime) ≠ 0 := hu.ne_zero
  have hzinv : ((fvNat zi : Nat) : ZMod fieldPrime) *
      ((fvNat J.Z' : Nat) : ZMod fieldPrime) = 1 := by
    rw [cast_of_mod Hzi.2]
    push_cast
    rw [← pow_succ, show fieldPrime - 2 + 1 = fieldPrime - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hz0
  have hc := affine_of_zinv hXe hYe hzinv
    (by rw [cast_of_mod Ht.2]; push_cast; ring) (by rw [cast_of_mod Ha.2]; push_cast; ring)
    (by rw [cast_of_mod Ht'.2]; push_cast; ring) (by rw [cast_of_mod Hb.2]; push_cast; ring)
  have hxa : fvNat a' = x := by
    rw [Ha'.2]
    exact (Nat.mod_eq_of_lt hx) ▸ (ZMod.natCast_eq_natCast_iff' _ _ _).1 hc.1
  have hyb : fvNat b' = y := by
    rw [Hb'.2]
    exact (Nat.mod_eq_of_lt hy) ▸ (ZMod.natCast_eq_natCast_iff' _ _ _).1 hc.2
  ispecialize HΦ $$ %(secp256k1.v4.JacobianPoint.mk a' b' z)
  iapply HΦ
  isplitl [X Y Z]
  · iapply jac_combine_dq _ (secp256k1.v4.JacobianPoint.mk a' b' z) _ Hpn
    iframe
  · ipureintro
    exact ⟨Ha'.1, Hb'.1, Hz.1, by rw [Hz.2]; rfl, by rw [hxa, hyb]⟩

/-- The byte-point table: 32 windows, window `w` the multiples of `256^(31-w)⋅G`
(`WindowRep`). -/
def TableRep (T : List (GoArray secp256k1.v4.JacobianPoint 256)) : Prop :=
  T.length = 32 ∧ ∀ w, w < 32 →
    WindowRep (T.getD w (zero_val _)).arr (Point.smul (256 ^ (31 - w)) Point.generator)

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- Storing, at index `k ≤ 31` of a table whose windows above `k` are those of
`256^(31-w)⋅G` and whose windows up to `k` are zero, a window for
`256^(31-k)⋅G` leaves the windows above `k - 1` filled and those up to
`k - 1` zero. -/
theorem tableInv_step (T : List (GoArray secp256k1.v4.JacobianPoint 256))
    (ws : List secp256k1.v4.JacobianPoint) {k : Int} (hk0 : 0 ≤ k) (hk : k ≤ 31)
    (HT : T.length = 32)
    (Hws : WindowRep ws (Point.smul (256 ^ (31 - k.toNat)) Point.generator))
    (Hhigh : ∀ w : Nat, k < (w : Int) → w < 32 →
      WindowRep (T.getD w (zero_val _)).arr (Point.smul (256 ^ (31 - w)) Point.generator))
    (Hlow : ∀ w : Nat, (w : Int) ≤ k → T.getD w (zero_val _) = zero_val _) :
    (T.set k.toNat (array.mk 256 ws)).length = 32 ∧
    (∀ w : Nat, k - 1 < (w : Int) → w < 32 →
      WindowRep ((T.set k.toNat (array.mk 256 ws)).getD w (zero_val _)).arr
        (Point.smul (256 ^ (31 - w)) Point.generator)) ∧
    (∀ w : Nat, (w : Int) ≤ k - 1 →
      (T.set k.toNat (array.mk 256 ws)).getD w (zero_val _) = zero_val _) := by
  refine ⟨by rw [List.length_set, HT], ?_, ?_⟩
  · intro w hw1 hw2
    by_cases hwk : w = k.toNat
    · subst hwk
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [HT]; omega),
        Option.getD_some]
      exact Hws
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwk),
        ← List.getD_eq_getElem?_getD]
      exact Hhigh w (by omega) hw2
  · intro w hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      ← List.getD_eq_getElem?_getD]
    exact Hlow w (by omega)

/-- With the field and group contracts, `computeBytePoints(t)` on a zero table
stores the byte-point table (`TableRep`): 32 windows, window `w` the window of
`256^(31-w)⋅G`, so that entry `i` of window `w` is Go's affine form of
`(i·256^(31-w))⋅G`. -/
theorem wpComputeBytePoints (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    [secp256k1.v4.bytePointTable.TypeAssumptions]
    [FuncUnfold secp256k1.v4.computeBytePoints [] secp256k1.v4.computeBytePoints.impl]
    [FuncUnfold secp256k1.v4.computeWindow [] secp256k1.v4.computeWindow.impl]
    [FuncUnfold secp256k1.v4.windowToAffine [] secp256k1.v4.windowToAffine.impl]
    [FuncUnfold secp256k1.v4.makeJacobianG [] secp256k1.v4.makeJacobianG.impl]
    (t : Loc) :
    {{ (t ↦ (zero_val secp256k1.v4.bytePointTable) : IProp GF) }}
      (App (Val #(functions secp256k1.v4.computeBytePoints [])) (Val #t))
    {{ RET #(); ∃ T : List (GoArray secp256k1.v4.JacobianPoint 256),
        t ↦ (array.mk 32 T : secp256k1.v4.bytePointTable) ∗ ⌜TableRep T⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply (wpMakeJacobianG A) as %Jg %HJg
  obtain ⟨hJg, hJgz⟩ := HJg
  have hgon := Point.generator_onCurve
  rw [generator_eq] at hJg hgon
  have hbase0 := affRep_of_jacRep hJg hJgz hgon.1 hgon.2.1
  rw [← generator_eq] at hbase0
  try wp_auto
  have hzw : (zero_val (GoArray secp256k1.v4.JacobianPoint 256)) =
      (array.mk 256 (List.replicate 256 (zero_val secp256k1.v4.JacobianPoint)) :
        GoArray secp256k1.v4.JacobianPoint 256) := rfl
  ihave IH : iprop(∃ (k : w64) (jb : secp256k1.v4.JacobianPoint)
      (T : List (GoArray secp256k1.v4.JacobianPoint 256)),
      "bn" ∷ byteNum_ptr ↦ k ∗ "base" ∷ base_ptr ↦ jb ∗
      "Ht" ∷ t ↦ (array.mk 32 T : secp256k1.v4.bytePointTable) ∗
      "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k ≤ 31 ∧ T.length = 32 ∧
        (0 ≤ sint.Z k →
          AffRep jb (Point.smul (256 ^ (31 - (sint.Z k).toNat)) Point.generator)) ∧
        (∀ w : Nat, sint.Z k < (w : Int) → w < 32 →
          WindowRep (T.getD w (zero_val _)).arr (Point.smul (256 ^ (31 - w)) Point.generator)) ∧
        (∀ w : Nat, (w : Int) ≤ sint.Z k → T.getD w (zero_val _) = zero_val _)⌝)
      $$ [byteNum base Ht]
  · iexists (W64 31), Jg, (zero_val secp256k1.v4.bytePointTable).arr
    iframe
    ipureintro
    have hzt : (zero_val secp256k1.v4.bytePointTable).arr =
        List.replicate 32 (zero_val (GoArray secp256k1.v4.JacobianPoint 256)) := rfl
    refine ⟨by decide, by decide, by rw [hzt, List.length_replicate], ?_, ?_, ?_⟩
    · intro _
      rw [show (sint.Z (W64 31)).toNat = 31 by decide, Nat.sub_self, pow_zero,
        Point.smul_one Point.generator_onCurve]
      exact hbase0
    · intro w hw1 hw2
      have : sint.Z (W64 31) = 31 := by decide
      omega
    · intro w hw
      have : sint.Z (W64 31) = 31 := by decide
      rw [hzt, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega),
        Option.getD_some]
  wp_for IH
  obtain ⟨Hkm, Hk31, HT, Hjb, Hhigh, Hlow⟩ := Hk
  wp_if_destruct
  · have h0 : sint.Z (W64 0) = 0 := by decide
    have hk0 : 0 ≤ sint.Z k := by
      exact h0 ▸ Hif
    have hidx : 0 ≤ sint.Z k ∧ sint.Z k < 32 := ⟨hk0, by omega⟩
    have hkn : ((sint.Z k).toNat : Int) = sint.Z k := Int.toNat_of_nonneg hk0
    have hTk : T[(sint.Z k).toNat]? = some (zero_val (GoArray secp256k1.v4.JacobianPoint 256)) := by
      rw [← Hlow (sint.Z k).toNat (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [HT]; omega), Option.getD_some]
    icases array_acc (V := GoArray secp256k1.v4.JacobianPoint 256) t (sint.Z k) (DFrac.own 1) 32
      (array.mk 32 T) _ hidx.1 hTk $$ Ht with ⟨Hwin, Htclose⟩
    simp only [hidx, _root_.and_self, ↓reduceIte]
    rw [hzw]
    try wp_auto
    set e := 31 - (sint.Z k).toNat with he
    have hjb := Hjb hk0
    have hBon := Point.smul_onCurve Point.generator_onCurve (256 ^ e)
    have hne : ∀ i, 1 ≤ i → i < 256 → Point.smul i (Point.smul (256 ^ e) Point.generator) ≠
        .infinity := by
      intro i hi1 hi2
      refine window_ne_infinity hi1 (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show i ≤ 255 by omega))
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (show e ≤ 31 by omega))) (by norm_num)))
    wp_apply (wpComputeWindow A B G _ base_ptr jb _ (DFrac.own 1) hjb hBon hne)
      $$ [$Hwin $base] as ⟨%ws, Hwin, base, %Hws⟩
    try wp_auto
    obtain ⟨Hl, Ht', Hd⟩ := tableInv_step T ws hk0 (by omega) HT Hws Hhigh Hlow
    have hkm1 : sint.Z (k - W64 1) = sint.Z k - 1 := by word
    have hww := Hws
    obtain ⟨Hwl, -, Hwi⟩ := hww
    wp_if_destruct
    · have hkpos : 0 < sint.Z k := by
        exact h0 ▸ Hif
      have hidx2 : 0 ≤ sint.Z (W64 256 - W64 1) ∧ sint.Z (W64 256 - W64 1) < 256 := by decide
      have h255 : (sint.Z (W64 256 - W64 1)).toNat = 255 := by decide
      obtain ⟨J255, HJ255⟩ : ∃ J, ws[(sint.Z (W64 256 - W64 1)).toNat]? = some J :=
        ⟨_, List.getElem?_eq_getElem (by rw [Hwl, h255]; norm_num)⟩
      have hJ255 : ws.getD 255 (zero_val _) = J255 := by
        rw [← h255, List.getD_eq_getElem?_getD, HJ255, Option.getD_some]
      have hA255 := Hwi 255 (by norm_num) (by norm_num)
      rw [hJ255] at hA255
      icases array_acc (V := secp256k1.v4.JacobianPoint) _ (sint.Z (W64 256 - W64 1))
        (DFrac.own 1) 256 (array.mk 256 ws) J255 hidx2.1 HJ255 $$ Hwin with ⟨He, Heclose⟩
      try wp_auto
      wp_apply (G.addNonConst _ base_ptr next_ptr J255 jb (zero_val _)
        (Point.smul 255 (Point.smul (256 ^ e) Point.generator))
        (Point.smul (256 ^ e) Point.generator) (DFrac.own 1) (DFrac.own 1) hA255.jacRep
        hjb.jacRep (Point.smul_onCurve hBon _) hBon) $$ [$He $base $next]
        as %Jn ⟨He, base, next, %HJn⟩
      ihave Hwin := Heclose $$ %_ He
      rw [list_set_getElem?_self ws _ J255 HJ255]
      try wp_auto
      have h256 : Point.add (Point.smul 255 (Point.smul (256 ^ e) Point.generator))
          (Point.smul (256 ^ e) Point.generator) =
          Point.smul (256 ^ (e + 1)) Point.generator := by
        rw [show (255 : Nat) = 256 - 1 by norm_num, smul_pred_add hBon (by norm_num),
          ← Point.smul_mul Point.generator_onCurve, ← pow_succ']
      rw [h256] at HJn
      have hne' : Point.smul (256 ^ (e + 1)) Point.generator ≠ .infinity := by
        have hpow : 256 ^ (e + 1) < 256 ^ 32 - 2 ^ 130 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (show e + 1 ≤ 31 by omega))
            (by norm_num)
        have := window_ne_infinity (i := 1) (e := e + 1) le_rfl (by rw [one_mul]; exact hpow)
        rwa [Point.smul_one (Point.smul_onCurve Point.generator_onCurve _)] at this
      obtain ⟨x, y, hxy, hx, hy⟩ := affine_of_onCurve
        (Point.smul_onCurve Point.generator_onCurve (256 ^ (e + 1))) hne'
      rw [hxy] at HJn
      wp_apply (wpToAffineZ A B next_ptr Jn x y HJn hx hy) $$ [$next] as %Jn' ⟨next, %HJn'⟩
      try wp_auto
      wp_apply (wpJacobianSet base_ptr next_ptr jb Jn' (DFrac.own 1)) $$ [$base $next]
        as ⟨base, next⟩
      try wp_auto
      ihave Ht := Htclose $$ %(array.mk 256 ws) Hwin
      wp_for_post
      iframe
      iexists k - W64 1, Jn', T.set (sint.Z k).toNat (array.mk 256 ws)
      iframe
      ipureintro
      rw [hkm1]
      refine ⟨by omega, by omega, Hl, ?_, Ht', Hd⟩
      intro _
      rw [show 31 - (sint.Z k - 1).toNat = e + 1 by omega, hxy]
      exact HJn'
    · have hkz : sint.Z k = 0 := by
        have : ¬ 0 < sint.Z k := h0 ▸ Hif
        omega
      try wp_auto
      ihave Ht := Htclose $$ %(array.mk 256 ws) Hwin
      wp_for_post
      iframe
      iexists k - W64 1, jb, T.set (sint.Z k).toNat (array.mk 256 ws)
      iframe
      ipureintro
      rw [hkm1]
      refine ⟨by omega, by omega, Hl, fun h => absurd h (by omega), Ht', Hd⟩
  · have h0 : sint.Z (W64 0) = 0 := by decide
    have hkm : sint.Z k = -1 := by
      have : ¬ 0 ≤ sint.Z k := h0 ▸ Hif
      omega
    try wp_auto
    iapply HΦ
    iexists T
    iframe
    ipureintro
    exact ⟨HT, fun w hw => Hhigh w (by omega) hw⟩

end
end TxscriptSecp
end Perennial
