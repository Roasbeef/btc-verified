import Txscript.Crypto.Secp.Copy
import Txscript.Crypto.Secp.Limbs
import Txscript.Crypto.Hash.Sha1Base
import BtcLean.Crypto.Secp256k1.Order

/-!
  # The checked scalar inverse, from its body

  The dcrd fork computes `ModNScalar.InverseValNonConst(val)` in three parts:
  `inverseCandidate`, left untranslated because it calls `math/big`, returns
  32 candidate bytes; `inverseValChecked` turns them into a scalar `w` with
  `SetBytes`, keeps `w` when `w·val` equals one (`Mul2`, `SetInt`, `Equals`),
  and otherwise calls `inverseFermat`, the binary exponentiation `val^(n-2)`
  over the bits of `n - 2` with a temporary receiver for every `Mul2`. Zero
  is handled first and gives zero.

  `wpInverseValNonConst` proves the contract the ECDSA verifier uses,
  `ScalarInverseValNonConstContract` (the scalar `Ecdsa.scalarInv (msNat a)`,
  for every input), from the bodies, the field and scalar contracts of
  `SecpArith`, and `InverseCandidateContract`, which states only that the
  helper returns some 32 bytes and gives its argument back. The checked path
  rests on uniqueness of inverses modulo the prime `n`
  (`eq_scalarInv_of_mul`, through `Ecdsa.natCast_scalarInv`); the fallback on
  a loop invariant: after `k` steps the accumulator is `a ^ fermatPrefix k`,
  the power of the first `k` bits of `n - 2`, and `fermatPrefix 256 = n - 2`.
  The word and bit Go reads at each step are checked for all 256 steps by
  kernel evaluation (`fermatWords_index`, `fermatWords_bit`).

  `ModNScalar.Equals`, `Zero` and `SetInt` are proved from their bodies here
  too: `limbs8_split` and `limbs8_combine` give the eight limb points-to of a
  scalar at the indices Goose computes.

  Checked claims:
  * `eq_scalarInv_of_mul`, `scalarInv_zero`, `scalarInv_lt`: the inverse
    modulo `n` is unique, sends `0` to `0`, and is below `n`.
  * `fermatPrefix_succ`, `fermatPrefix_zero`, `fermatPrefix_256`: the bit
    prefixes of `n - 2`.
  * `wpScalarEquals`, `wpScalarZero`, `wpScalarSetInt`: the three scalar
    methods from their bodies.
  * `wpInverseFermat`: `inverseFermat(val, result)` stores `scalarInv`.
  * `wpInverseValChecked`: `inverseValChecked(val, candidate)` stores
    `scalarInv` for any 32 candidate bytes.
  * `wpInverseValNonConst`: `ScalarInverseValNonConstContract`.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

/-- The eight limb indices as Goose computes them. -/
theorem limbIdx :
    sint.Z (W64 0) = ((0 : Nat) : Int) ∧ sint.Z (W64 1) = ((0 + 1 : Nat) : Int) ∧
    sint.Z (W64 2) = ((0 + 1 + 1 : Nat) : Int) ∧ sint.Z (W64 3) = ((0 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 4) = ((0 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 5) = ((0 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 6) = ((0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 7) = ((0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) := by
  decide

/-- Eight 32-bit words agree exactly when the OR of their XORs is zero. -/
theorem xor_or_eq_zero_iff (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : w32) :
    (a0 ^^^ b0 ||| a1 ^^^ b1 ||| a2 ^^^ b2 ||| a3 ^^^ b3 ||| a4 ^^^ b4 ||| a5 ^^^ b5 |||
      a6 ^^^ b6 ||| a7 ^^^ b7 = W32 0) ↔
      [a0, a1, a2, a3, a4, a5, a6, a7] = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 : (W32 0 : w32) = 0#32 := rfl
  simp only [h0, List.cons.injEq, and_true, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff,
    and_assoc]

/-- Two scalars of eight limbs denote the same number exactly when their limbs
agree. -/
theorem msNat_eq_iff [GooseExts] {l m : List w32} (hl : l.length = 8) (hm : m.length = 8) :
    limbsNat 32 l = limbsNat 32 m ↔ l = m :=
  ⟨fun h => limbsNat_inj (by rw [hl, hm]) (fun x _ => x.isLt) (fun x _ => x.isLt) h,
    fun h => h ▸ rfl⟩

/-- The scalar inverse is below `n`. -/
theorem scalarInv_lt (a : Nat) : Ecdsa.scalarInv a < groupOrder := by
  rw [Ecdsa.scalarInv, powMod_eq]
  exact Nat.mod_lt _ (by unfold groupOrder; decide)

/-- A number below `n` whose product with `a` is `1` modulo `n` is the inverse
`scalarInv a`: inverses modulo the prime `n` are unique. -/
theorem eq_scalarInv_of_mul {w a : Nat} (hw : w < groupOrder) (h : w * a % groupOrder = 1) :
    w = Ecdsa.scalarInv a := by
  have hz : (w : ZMod groupOrder) * (a : ZMod groupOrder) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, h, Nat.cast_one]
  have hinv : (w : ZMod groupOrder) = ((Ecdsa.scalarInv a : Nat) : ZMod groupOrder) := by
    rw [Ecdsa.natCast_scalarInv]
    exact eq_inv_of_mul_eq_one_left hz
  rw [ZMod.natCast_eq_natCast_iff'] at hinv
  rwa [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (scalarInv_lt a)] at hinv

/-- The inverse of zero is zero. -/
theorem scalarInv_zero : Ecdsa.scalarInv 0 = 0 := by
  have h := Ecdsa.natCast_scalarInv 0
  rw [Nat.cast_zero, inv_zero, ZMod.natCast_eq_zero_iff] at h
  exact Nat.eq_zero_of_dvd_of_lt h (scalarInv_lt 0)

/-- The exponent of the Fermat inverse: `n - 2`. -/
abbrev fermatExp : Nat := groupOrder - 2

/-- The value of the first `k` of the 256 bits of `n - 2`, most significant
first. -/
def fermatPrefix (k : Nat) : Nat := fermatExp / 2 ^ (256 - k)

/-- No bits read: the prefix is `0`. -/
theorem fermatPrefix_zero : fermatPrefix 0 = 0 :=
  Nat.div_eq_of_lt (by unfold fermatExp groupOrder; decide)

/-- All 256 bits read: the prefix is `n - 2`. -/
theorem fermatPrefix_256 : fermatPrefix 256 = groupOrder - 2 := by
  simp [fermatPrefix]

/-- Reading bit `k` doubles the prefix and adds the bit. -/
theorem fermatPrefix_succ {k : Nat} (hk : k < 256) :
    fermatPrefix (k + 1) = 2 * fermatPrefix k + fermatExp / 2 ^ (255 - k) % 2 := by
  unfold fermatPrefix
  have h1 : 256 - (k + 1) = 255 - k := by omega
  have h2 : 256 - k = (255 - k) + 1 := by omega
  rw [h1, h2, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize fermatExp / 2 ^ (255 - k) = x
  omega

/-- The 32-bit words of `n - 2`, most significant first, as the Go literal
`orderMinusTwo` holds them. -/
def fermatWords : List w32 :=
  [W32 4294967295, W32 4294967295, W32 4294967295, W32 4294967294, W32 3132021990,
    W32 2940772411, W32 3218235020, W32 3493216575]

set_option maxRecDepth 100000 in
/-- Go's word index `i / 32` stays below 8 and selects `fermatWords[k / 32]`. -/
theorem fermatWords_index : ∀ k : Fin 256,
    (0 ≤ sint.Z (BitVec.sdiv (W64 ((k : Nat) : Int)) (W64 32)) ∧
      sint.Z (BitVec.sdiv (W64 ((k : Nat) : Int)) (W64 32)) < 8) ∧
    fermatWords[(sint.Z (BitVec.sdiv (W64 ((k : Nat) : Int)) (W64 32))).toNat]? =
      some (fermatWords.getD ((k : Nat) / 32) 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Go's bit test on `orderMinusTwo[i / 32]` is bit `255 - i` of `n - 2`. -/
theorem fermatWords_bit : ∀ k : Fin 256,
    (fermatWords.getD ((k : Nat) / 32) 0 >>>
        W64 (uint.Z (W32 31 - W32 (sint.Z (BitVec.srem (W64 ((k : Nat) : Int)) (W64 32))))) &&&
        W32 1 = W32 1) ↔ fermatExp / 2 ^ (255 - (k : Nat)) % 2 = 1 := by
  decide +kernel

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- An array of eight words is the eight points-to of its elements, at the
indices Goose computes, at a non-null address. -/
theorem limbs8_split (p : Loc) (a0 a1 a2 a3 a4 a5 a6 a7 : w32) (dq : DFrac) :
    typedPointsto (GF := GF) p (array.mk 8 [a0, a1, a2, a3, a4, a5, a6, a7] : GoArray w32 8) dq ⊢
      iprop(typedPointsto (arrayIndexRef w32 (sint.Z (W64 0)) p) a0 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 1)) p) a1 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 2)) p) a2 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 3)) p) a3 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 4)) p) a4 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 5)) p) a5 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 6)) p) a6 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 7)) p) a7 dq ∗ ⌜p ≠ null⌝) := by
  iintro H
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
  ihave H := typedPointsto_split _ _ _ $$ H
  simp only [TypedPointsto.typedPointstoDef]
  icases H with ⟨%Hlen, H⟩
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := limbIdx
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  icases H with ⟨H0, H1, H2, H3, H4, H5, H6, H7, -⟩
  iframe
  ipureintro
  exact Hnn

/-- The eight element points-to at a non-null address give back the array. -/
theorem limbs8_combine (p : Loc) (a0 a1 a2 a3 a4 a5 a6 a7 : w32) (dq : DFrac) (h : p ≠ null) :
    iprop(typedPointsto (GF := GF) (arrayIndexRef w32 (sint.Z (W64 0)) p) a0 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 1)) p) a1 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 2)) p) a2 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 3)) p) a3 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 4)) p) a4 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 5)) p) a5 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 6)) p) a6 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 7)) p) a7 dq) ⊢
      typedPointsto p (array.mk 8 [a0, a1, a2, a3, a4, a5, a6, a7] : GoArray w32 8) dq := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := limbIdx
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  isplit
  · ipureintro; rfl
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    isplitl [H7]; · iexact H7
    iempintro

variable [secp256k1.v4.ModNScalar.TypeAssumptions]

omit [secp256k1.v4.ModNScalar.TypeAssumptions] in
/-- The points-to of a scalar's limb array gives back the scalar's points-to. -/
theorem ms_combine (s : Loc) (l : GoArray w32 8) (dq : DFrac) (h : s ≠ null) :
    typedPointsto (GF := GF) (structFieldRef secp256k1.v4.ModNScalar go!"n" s) l dq ⊢
      s ↦{dq} (secp256k1.v4.ModNScalar.mk l) := by
  iintro H
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- `s.Equals(a)` on two scalars of eight limbs returns whether they denote the
same number. -/
theorem wpScalarEquals (s a : Loc) (v w : secp256k1.v4.ModNScalar) (dq dq' : DFrac)
    (hv : v.n'.arr.length = 8) (hw : w.n'.arr.length = 8) :
    {{ (s ↦{dq} v ∗ a ↦{dq'} w : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"Equals" #s))
        (Val #a))
    {{ RET #(decide (msNat v = msNat w)); s ↦{dq} v ∗ a ↦{dq'} w }} := by
  obtain ⟨⟨l⟩⟩ := v
  obtain ⟨⟨m⟩⟩ := w
  simp only at hv hw
  match l, m, hv, hw with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _ =>
    wp_start as ⟨Hs, Ha⟩
    ihave %Hsn := typedPointsto_not_null _ _ _ $$ Hs
    ihave %Han := typedPointsto_not_null _ _ _ $$ Ha
    iStructNamedPrefix Hs "S"
    iStructNamedPrefix Ha "A"
    ihave ⟨S0, S1, S2, S3, S4, S5, S6, S7, %Hsn'⟩ := limbs8_split _ _ _ _ _ _ _ _ _ _ $$ Sn
    ihave ⟨A0, A1, A2, A3, A4, A5, A6, A7, %Han'⟩ := limbs8_split _ _ _ _ _ _ _ _ _ _ $$ An
    wp_auto
    have hd : decide (a0 ^^^ b0 ||| a1 ^^^ b1 ||| a2 ^^^ b2 ||| a3 ^^^ b3 ||| a4 ^^^ b4 |||
        a5 ^^^ b5 ||| a6 ^^^ b6 ||| a7 ^^^ b7 = W32 0) =
        decide (msNat ⟨⟨[a0, a1, a2, a3, a4, a5, a6, a7]⟩⟩ =
          msNat ⟨⟨[b0, b1, b2, b3, b4, b5, b6, b7]⟩⟩) := by
      simp only [msNat]
      exact decide_eq_decide.mpr ((xor_or_eq_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
        (msNat_eq_iff rfl rfl).symm)
    rw [hd]
    iapply HΦ
    ihave Sn := limbs8_combine _ _ _ _ _ _ _ _ _ _ Hsn' $$ [S0 S1 S2 S3 S4 S5 S6 S7]
    · iframe
    ihave An := limbs8_combine _ _ _ _ _ _ _ _ _ _ Han' $$ [A0 A1 A2 A3 A4 A5 A6 A7]
    · iframe
    isplitl [Sn]
    · iapply ms_combine _ _ _ Hsn
      iexact Sn
    · iapply ms_combine _ _ _ Han
      iexact An

/-- `s.Zero()` on a scalar of eight limbs stores zero in every limb. -/
theorem wpScalarZero (s : Loc) (v0 : secp256k1.v4.ModNScalar) (hv : v0.n'.arr.length = 8) :
    {{ (s ↦ v0 : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"Zero" #s))
        (Val #()))
    {{ RET #(); s ↦ (secp256k1.v4.ModNScalar.mk (array.mk 8
        [W32 0, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0])) }} := by
  obtain ⟨⟨l⟩⟩ := v0
  simp only at hv
  match l, hv with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    wp_start as Hs
    ihave %Hsn := typedPointsto_not_null _ _ _ $$ Hs
    iStructNamedPrefix Hs "S"
    ihave ⟨S0, S1, S2, S3, S4, S5, S6, S7, %Hsn'⟩ := limbs8_split _ _ _ _ _ _ _ _ _ _ $$ Sn
    wp_auto
    iapply HΦ
    ihave Sn := limbs8_combine _ _ _ _ _ _ _ _ _ _ Hsn' $$ [S0 S1 S2 S3 S4 S5 S6 S7]
    · iframe
    iapply ms_combine _ _ _ Hsn
    iexact Sn

/-- `s.SetInt(ui)` on a scalar of eight limbs stores `ui` in the low limb and
zero in the others, and returns `s`. -/
theorem wpScalarSetInt (s : Loc) (v0 : secp256k1.v4.ModNScalar) (ui : w32)
    (hv : v0.n'.arr.length = 8) :
    {{ (s ↦ v0 : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"SetInt" #s))
        (Val #ui))
    {{ RET #s; s ↦ (secp256k1.v4.ModNScalar.mk (array.mk 8
        [ui, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0])) }} := by
  wp_start as Hs
  try wp_auto
  wp_apply (wpScalarZero s v0 hv) $$ [$Hs] as Hs
  ihave %Hsn := typedPointsto_not_null _ _ _ $$ Hs
  iStructNamedPrefix Hs "S"
  ihave ⟨S0, S1, S2, S3, S4, S5, S6, S7, %Hsn'⟩ := limbs8_split _ _ _ _ _ _ _ _ _ _ $$ Sn
  try wp_auto
  iapply HΦ
  ihave Sn := limbs8_combine _ _ _ _ _ _ _ _ _ _ Hsn' $$ [S0 S1 S2 S3 S4 S5 S6 S7]
  · iframe
  iapply ms_combine _ _ _ Hsn
  iexact Sn

/-- With the scalar contracts, `inverseFermat(val, result)` for a valid scalar
`a` at `val` stores `scalarInv a` (`a^(n-2) mod n`) in `result` and leaves
`val` unchanged. -/
theorem wpInverseFermat [secp256k1.v4.FieldVal.TypeAssumptions]
    [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
    (A : SecpArith GF)
    [FuncUnfold secp256k1.v4.inverseFermat [] secp256k1.v4.inverseFermat.impl]
    (val result : Loc) (va r0 : secp256k1.v4.ModNScalar) (dq : DFrac) (hva : MsValid va) :
    {{ (val ↦{dq} va ∗ result ↦ r0 : IProp GF) }}
      (App (App (Val #(functions secp256k1.v4.inverseFermat [])) (Val #val)) (Val #result))
    {{ RET #(); val ↦{dq} va ∗ ∃ r : secp256k1.v4.ModNScalar, result ↦ r ∗
        ⌜MsValid r ∧ msNat r = Ecdsa.scalarInv (msNat va)⌝ }} := by
  wp_start as ⟨Hv, Hr⟩
  try wp_auto
  wp_apply (wpScalarSetInt acc_ptr _ (W32 1) rfl) $$ [$acc] as acc
  try wp_auto
  have hwords : (((((((((List.replicate 8 (zero_val w32)).set 0 (W32 4294967295)).set
      (sint.nat (W64 (0 + 1))) (W32 4294967295)).set (sint.nat (W64 (0 + 1 + 1)))
      (W32 4294967295)).set (sint.nat (W64 (0 + 1 + 1 + 1))) (W32 4294967294)).set
      (sint.nat (W64 (0 + 1 + 1 + 1 + 1))) (W32 3132021990)).set
      (sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1))) (W32 2940772411)).set
      (sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1))) (W32 3218235020)).set
      (sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1))) (W32 3493216577 - W32 2)) =
      fermatWords := by decide
  rw [hwords]
  clear hwords
  ihave IH : iprop(∃ (k : Nat) (av tv : secp256k1.v4.ModNScalar),
      "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "acc" ∷ acc_ptr ↦ av ∗ "tmp" ∷ tmp_ptr ↦ tv ∗
      "%Hk" ∷ ⌜k ≤ 256 ∧ MsValid av ∧
        msNat av = msNat va ^ fermatPrefix k % groupOrder⌝) $$ [i acc tmp]
  · iexists 0, _, _
    iframe
    ipureintro
    have hone : msNat ⟨array.mk 8 [W32 1, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0]⟩ = 1 :=
      by simp [msNat, limbsNat]
    refine ⟨by omega, ⟨rfl, by rw [hone]; unfold groupOrder; decide⟩, ?_⟩
    rw [hone, fermatPrefix_zero, pow_zero]
    unfold groupOrder; decide
  wp_for IH
  obtain ⟨Hk, Hav, Hacc⟩ := Hk
  wp_if_destruct
  · have hk : k < 256 := by word
    icases (typedPointsto_half_split acc_ptr av 1).1 $$ acc with ⟨acc1, acc2⟩
    wp_apply (A.scalarMul2 tmp_ptr acc_ptr acc_ptr tv av av (DFrac.own (1 : Qp).half)
      (DFrac.own (1 : Qp).half) Hav Hav) $$ [$tmp $acc1 $acc2] as %t1 ⟨tmp, acc1, acc2, %Ht1⟩
    ihave acc := (typedPointsto_half_split acc_ptr av 1).2 $$ [acc1 acc2]
    · iframe
    try wp_auto
    wp_apply (wpScalarSet acc_ptr tmp_ptr av t1 (DFrac.own 1)) $$ [$acc $tmp] as ⟨acc, tmp⟩
    try wp_auto
    obtain ⟨hidx, hlook⟩ := fermatWords_index ⟨k, hk⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hidx)]
    wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) orderMinusTwo_ptr 8 _
      (sint.Z (BitVec.sdiv (W64 (k : Int)) (W64 32))) _ hidx.1 hlook $$ [orderMinusTwo]
      as orderMinusTwo
    · iexact orderMinusTwo
    try wp_auto
    have hsq : msNat t1 = msNat va ^ (2 * fermatPrefix k) % groupOrder := by
      rw [Ht1.2, Hacc, ← Nat.mul_mod, ← pow_add, two_mul]
    have hbit := fermatWords_bit ⟨k, hk⟩
    simp only at hbit
    wp_if_destruct
    · -- Bit set: multiply by the input.
      wp_apply (A.scalarMul2 tmp_ptr acc_ptr val t1 t1 va (DFrac.own 1) dq Ht1.1 hva)
        $$ [$tmp $acc $Hv] as %t2 ⟨tmp, acc, Hv, %Ht2⟩
      try wp_auto
      wp_apply (wpScalarSet acc_ptr tmp_ptr t1 t2 (DFrac.own 1)) $$ [$acc $tmp] as ⟨acc, tmp⟩
      try wp_auto
      wp_for_post
      iframe
      iexists k + 1, t2, t2
      rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      refine ⟨by omega, Ht2.1, ?_⟩
      rw [Ht2.2, fermatPrefix_succ hk, hbit.1 Hif, hsq, Nat.mod_mul_mod, ← pow_succ]
    · -- Bit clear.
      wp_for_post
      iframe
      iexists k + 1, t1, t1
      rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      refine ⟨by omega, Ht1.1, ?_⟩
      have h0 : fermatExp / 2 ^ (255 - k) % 2 = 0 := by
        have := hbit.not.1 Hif; omega
      rw [fermatPrefix_succ hk, h0, Nat.add_zero, hsq]
  · have hk : k = 256 := by word
    subst hk
    try wp_auto
    wp_apply (wpScalarSet result acc_ptr r0 av (DFrac.own 1)) $$ [$Hr $acc] as ⟨Hr, acc⟩
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    refine ⟨Hav, ?_⟩
    rw [Hacc, fermatPrefix_256, Ecdsa.scalarInv, powMod_eq]


/-- With the scalar contracts, `s.inverseValChecked(val, cand)` for a valid
scalar `a` at `val` and any 32 bytes at `cand` stores `scalarInv a` in `s`,
whether the candidate is the inverse or not, and returns `s`. -/
theorem wpInverseValChecked [secp256k1.v4.FieldVal.TypeAssumptions]
    [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
    (A : SecpArith GF)
    [FuncUnfold secp256k1.v4.inverseFermat [] secp256k1.v4.inverseFermat.impl]
    (s val cand : Loc) (v0 va : secp256k1.v4.ModNScalar) (cb : GoArray w8 32) (dq dqc : DFrac)
    (hva : MsValid va) (hcb : cb.arr.length = 32) :
    {{ (s ↦ v0 ∗ val ↦{dq} va ∗ cand ↦{dqc} cb : IProp GF) }}
      (App (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty)
        go!"inverseValChecked" #s)) (Val #val)) (Val #cand))
    {{ (v : secp256k1.v4.ModNScalar), RET #s; s ↦ v ∗ val ↦{dq} va ∗ cand ↦{dqc} cb ∗
        ⌜MsValid v ∧ msNat v = Ecdsa.scalarInv (msNat va)⌝ }} := by
  wp_start as ⟨Hs, Hv, Hc⟩
  try wp_auto
  wp_apply (A.scalarIsZero val va dq hva) $$ [$Hv] as Hv
  by_cases hz : msNat va = 0
  · simp only [hz, _root_.decide_true]
    try wp_auto
    wp_apply (wpScalarSet s result_ptr v0 _ (DFrac.own 1)) $$ [$Hs $result] as ⟨Hs, result⟩
    iapply HΦ
    iframe
    ipureintro
    have hz0 : msNat (zero_val secp256k1.v4.ModNScalar) = 0 := rfl
    rw [scalarInv_zero, hz0]
    exact ⟨⟨rfl, by rw [hz0]; unfold groupOrder; decide⟩, rfl⟩
  · simp only [hz, _root_.decide_false]
    try wp_auto
    wp_apply (A.scalarSetBytes result_ptr cand _ cb dqc hcb) $$ [$result $Hc]
      as %wv ⟨result, Hc, %Hwv⟩
    try wp_auto
    wp_apply (A.scalarMul2 prod_ptr result_ptr val _ wv va (DFrac.own 1) dq Hwv.1 hva)
      $$ [$prod $result $Hv] as %pv ⟨prod, result, Hv, %Hpv⟩
    try wp_auto
    wp_apply (wpScalarSetInt one_ptr _ (W32 1) rfl) $$ [$one] as one
    try wp_auto
    wp_apply (wpScalarEquals prod_ptr one_ptr pv _ (DFrac.own 1) (DFrac.own 1) Hpv.1.1 rfl)
      $$ [$prod $one] as ⟨prod, one⟩
    have hone : msNat ⟨array.mk 8 [W32 1, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0, W32 0]⟩ = 1 :=
      by simp [msNat, limbsNat]
    rw [hone]
    by_cases h1 : msNat pv = 1
    · simp only [h1, _root_.decide_true]
      try wp_auto
      wp_apply (wpScalarSet s result_ptr v0 wv (DFrac.own 1)) $$ [$Hs $result] as ⟨Hs, result⟩
      iapply HΦ
      iframe
      ipureintro
      refine ⟨Hwv.1, eq_scalarInv_of_mul Hwv.1.2 ?_⟩
      rw [← h1, Hpv.2]
    · simp only [h1, _root_.decide_false]
      try wp_auto
      wp_apply (wpInverseFermat A val result_ptr va wv dq hva) $$ [$Hv $result]
        as ⟨Hv, %r, result, %Hr⟩
      try wp_auto
      wp_apply (wpScalarSet s result_ptr v0 r (DFrac.own 1)) $$ [$Hs $result] as ⟨Hs, result⟩
      iapply HΦ
      iframe
      ipureintro
      exact Hr

/-- `ModNScalar.InverseValNonConst` meets `ScalarInverseValNonConstContract`,
from its body, the scalar contracts and `InverseCandidateContract`, which
claims nothing about the candidate's value. -/
theorem wpInverseValNonConst [secp256k1.v4.FieldVal.TypeAssumptions]
    [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
    (A : SecpArith GF) (Hc : InverseCandidateContract GF)
    [FuncUnfold secp256k1.v4.inverseFermat [] secp256k1.v4.inverseFermat.impl] :
    ScalarInverseValNonConstContract GF := by
  intro s a v0 va dq hva
  wp_start as ⟨Hs, Ha⟩
  try wp_auto
  wp_apply (A.scalarPutBytes a valBytes_ptr va _ dq hva) $$ [$Ha $valBytes] as ⟨Ha, valBytes⟩
  try wp_auto
  wp_apply (Hc valBytes_ptr _ (DFrac.own 1)) $$ [$valBytes] as %c ⟨valBytes, %Hcl⟩
  try wp_auto
  wp_apply (wpInverseValChecked A s a candidate_ptr v0 va c dq (DFrac.own 1) hva Hcl)
    $$ [$Hs $Ha $candidate] as %v ⟨Hs, Ha, candidate, %Hv⟩
  try wp_auto
  iapply HΦ
  iframe
  ipureintro
  exact Hv

end
end TxscriptSecp
end Perennial
