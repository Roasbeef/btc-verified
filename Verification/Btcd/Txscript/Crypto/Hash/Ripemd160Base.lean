import TxscriptGooseProof
import Txscript.Crypto.Hash.Ripemd160Pure
import Txscript.Crypto.Hash.Sha1Base

/-!
  # The `x/crypto/ripemd160` digest state and the package tables

  The definitions the proofs of `golang.org/x/crypto/ripemd160` share:

  * `Ripe.compressAll` split over a message's blocks (as Perennial's
    `crypto.sha1.compressAll` lemmas, re-proved for RIPEMD-160's
    compression);
  * `absorbedHX` and `absorbed`: a `digest` that has absorbed the message `m`
    holds in `s` the compression of `m`'s full blocks, in `x` the rest of
    `m`, in `nx` its length and in `tc` the length of `m` (mod `2^64`), with
    the lemmas for each buffer update of `Write` (as Perennial's
    `crypto/sha1` `Base.lean`);
  * `ripemdTables`: the four package variables `_n`, `_r`, `n_`, `r_` hold the
    values of their initialisers (`Ripe.goN` …), read-only. The package's
    Goose `initialize'` is dropped from the snapshot (its `init` registers the
    hash with `crypto`, which has no model); the generator copies the four
    initialisers into ripemd160's `spendPathVarsInit`, and
    `TxscriptInit.wpSpendPathInit` proves this fact from it.

  The state words reuse `crypto.sha1.stArr`: both hashes keep five `uint32`
  words in a `[5]uint32` array.

  Checked claims:
  * `compressAll_cons_block`, `compressAll_short`, `compressAll_append`,
    `compressAll_take`, `compressAll_take_succ`, `compressAll_append_short`.
  * `absorbedHX_fill`, `absorbedHX_fill_block`, `absorbedHX_blocks`,
    `absorbedHX_tail`: the buffer updates keep the invariant.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash
namespace Ripe

/-- Compressing a 64-byte block then the rest is compressing the whole. -/
theorem compressAll_cons_block (h : St) (blk m : List w8) (hb : blk.length = 64) :
    compressAll h (blk ++ m) = compressAll (compress h blk) m := by
  unfold compressAll
  have hl : (blk ++ m).length / 64 = m.length / 64 + 1 := by
    simp only [List.length_append, hb]; omega
  have hd : ∀ i : Nat, (blk ++ m).drop (64 * (i + 1)) = m.drop (64 * i) := by
    intro i
    rw [show 64 * (i + 1) = blk.length + 64 * i by rw [hb]; omega, ← List.drop_drop,
      List.drop_left]
  have h0 : ((blk ++ m).drop (64 * 0)).take 64 = blk := by
    simp [hb]
  rw [hl, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, h0]
  simp only [hd]

/-- A message shorter than a block compresses to the state itself. -/
theorem compressAll_short (h : St) (m : List w8) (hm : m.length < 64) : compressAll h m = h := by
  unfold compressAll
  rw [show m.length / 64 = 0 by omega]; rfl

/-- Compressing a whole number of blocks then the rest is compressing the whole. -/
theorem compressAll_append (h : St) (m1 m2 : List w8) (hm : m1.length % 64 = 0) :
    compressAll h (m1 ++ m2) = compressAll (compressAll h m1) m2 := by
  induction hk : m1.length / 64 generalizing h m1 with
  | zero =>
    have : m1 = [] := by apply List.eq_nil_of_length_eq_zero; omega
    subst this; simp [compressAll]
  | succ k ih =>
    have hlen : 64 ≤ m1.length := by omega
    obtain ⟨blk, rest, rfl, hb⟩ : ∃ blk rest, m1 = blk ++ rest ∧ blk.length = 64 :=
      ⟨m1.take 64, m1.drop 64, (List.take_append_drop 64 m1).symm, by simp; omega⟩
    simp only [List.length_append, hb] at hm hk
    rw [List.append_assoc, compressAll_cons_block _ _ _ hb, compressAll_cons_block _ _ _ hb]
    exact ih _ _ (by omega) (by omega)

/-- The compression of a message is that of its full blocks. -/
theorem compressAll_take (h : St) (m : List w8) :
    compressAll h m = compressAll h (m.take (64 * (m.length / 64))) := by
  have hm := List.take_append_drop (64 * (m.length / 64)) m
  conv => lhs; rw [← hm]
  have hl : (m.take (64 * (m.length / 64))).length = 64 * (m.length / 64) := by
    simp; omega
  rw [compressAll_append _ _ _ (by rw [hl]; omega), compressAll_short _ _ (by simp; omega)]

/-- The compression of one more block. -/
theorem compressAll_take_succ (h : St) (bs : List w8) (k : Nat)
    (hk : 64 * (k + 1) ≤ bs.length) :
    compressAll h (bs.take (64 * (k + 1))) =
      compress (compressAll h (bs.take (64 * k))) ((bs.drop (64 * k)).take 64) := by
  have e : bs.take (64 * (k + 1)) = bs.take (64 * k) ++ (bs.drop (64 * k)).take 64 := by
    rw [show 64 * (k + 1) = 64 * k + 64 by omega, List.take_add]
  rw [e, compressAll_append _ _ _ (by simp; omega)]
  have h64 : ((bs.drop (64 * k)).take 64).length = 64 := by simp; omega
  conv => lhs; rw [← List.append_nil ((bs.drop (64 * k)).take 64)]
  rw [compressAll_cons_block _ _ _ h64, compressAll_short _ _ (by simp)]

/-- The full blocks of `m` are those of its first `64 * q` bytes. -/
theorem compressAll_append_short (h : St) (m c : List w8)
    (hc : m.length % 64 + c.length < 64) :
    compressAll h (m ++ c) = compressAll h m := by
  rw [compressAll_take _ (m ++ c), compressAll_take _ m]
  have hq : (m ++ c).length / 64 = m.length / 64 := by simp only [List.length_append]; omega
  rw [hq, List.take_append_of_le_length (by omega)]

/-- `nL` reads Go's table `_n`. -/
theorem nL_eq (i : Nat) : nL i = goN[i]! := by
  rw [goTables_eq.1, nL]; simp [getElem!_def]

/-- `nR` reads Go's table `n_`. -/
theorem nR_eq (i : Nat) : nR i = goNp[i]! := by
  rw [goTables_eq.2.2.1, nR]; simp [getElem!_def]

/-- `rL` reads Go's table `_r`. -/
theorem rL_eq (i : Nat) : rL i = goR[i]! := by
  rw [goTables_eq.2.1, rL]
  simp only [getElem!_def, List.getElem?_map, Array.getElem?_toList]
  cases _root_.BtcLean.Ripemd160.leftShift[i]? <;> rfl

/-- `rR` reads Go's table `r_`. -/
theorem rR_eq (i : Nat) : rR i = goRp[i]! := by
  rw [goTables_eq.2.2.2, rR]
  simp only [getElem!_def, List.getElem?_map, Array.getElem?_toList]
  cases _root_.BtcLean.Ripemd160.rightShift[i]? <;> rfl

/-- One step, with the tables read from Go's. -/
theorem step_go (X : List w32) (a b c d e aa bb cc dd ee : w32) (i : Nat) :
    step X ((a, b, c, d, e), (aa, bb, cc, dd, ee)) i =
      ((e, (a + f i b c d + X[goN[i]!]! + kL i).rotateLeft (goR[i]!) + e, b, c.rotateLeft 10,
          d),
       (ee, (aa + f (79 - i) bb cc dd + X[goNp[i]!]! + kR i).rotateLeft (goRp[i]!) + ee, bb,
          cc.rotateLeft 10, dd)) := by
  simp only [step, nL_eq, nR_eq, rL_eq, rR_eq]

/-- A rotation amount below 32, as Go's `int`, rotates by itself. -/
theorem w64_toNat_mod (r : Nat) (h : r < 32) : (W64 (r : Int)).toNat % 32 = r := by
  simp [W64]; omega

/-- The left rotations of Go's table are below 32. -/
theorem goR_lt (i : Nat) (hi : i < 80) : goR[i]! < 32 := by
  rw [← rL_eq]; exact (rL_bounds i hi).2

/-- The right rotations of Go's table are below 32. -/
theorem goRp_lt (i : Nat) (hi : i < 80) : goRp[i]! < 32 := by
  rw [← rR_eq]; exact (rR_bounds i hi).2

/-- The left word indices of Go's table are below 16. -/
theorem goN_lt (i : Nat) (hi : i < 80) : goN[i]! < 16 := by
  rw [← nL_eq]; exact nL_lt i hi

/-- The right word indices of Go's table are below 16. -/
theorem goNp_lt (i : Nat) (hi : i < 80) : goNp[i]! < 16 := by
  rw [← nR_eq]; exact nR_lt i hi

/-- Reading an element of a table of `uint`s. -/
theorem goTable_getElem? (tbl : List Nat) (i : Nat) (hi : i < tbl.length) :
    (tbl.map fun n : Nat => W64 (n : Int))[i]? = some (W64 (tbl[i]! : Int)) := by
  simp [hi, getElem!_pos tbl i hi]

/-- `f` on steps 0–15. -/
theorem f_r1 {i : Nat} (x y z : w32) (h : i < 16) : f i x y z = x ^^^ y ^^^ z := by
  simp [f, h]
/-- `f` on steps 16–31. -/
theorem f_r2 {i : Nat} (x y z : w32) (h1 : 16 ≤ i) (h2 : i < 32) :
    f i x y z = x &&& y ||| ~~~x &&& z := by
  simp [f, h2, show ¬ i < 16 by omega]
/-- `f` on steps 32–47. -/
theorem f_r3 {i : Nat} (x y z : w32) (h1 : 32 ≤ i) (h2 : i < 48) :
    f i x y z = (x ||| ~~~y) ^^^ z := by
  simp [f, h2, show ¬ i < 16 by omega, show ¬ i < 32 by omega]
/-- `f` on steps 48–63. -/
theorem f_r4 {i : Nat} (x y z : w32) (h1 : 48 ≤ i) (h2 : i < 64) :
    f i x y z = x &&& z ||| y &&& ~~~z := by
  simp [f, h2, show ¬ i < 16 by omega, show ¬ i < 32 by omega, show ¬ i < 48 by omega]
/-- `f` on steps 64 on. -/
theorem f_r5 {i : Nat} (x y z : w32) (h1 : 64 ≤ i) : f i x y z = x ^^^ (y ||| ~~~z) := by
  simp [f, show ¬ i < 16 by omega, show ¬ i < 32 by omega, show ¬ i < 48 by omega,
    show ¬ i < 64 by omega]

/-- The left constants, as Go writes them. -/
theorem kL_go (i : Nat) :
    kL i = if i < 16 then 0 else if i < 32 then W32 1518500249 else if i < 48 then
      W32 1859775393 else if i < 64 then W32 2400959708 else W32 2840853838 := by
  unfold kL _root_.BtcLean.Ripemd160.leftConstant
  by_cases h1 : i < 16
  · simp only [h1, ite_true]; rfl
  by_cases h2 : i < 32
  · simp only [h1, h2, ite_true, ite_false]; rfl
  by_cases h3 : i < 48
  · simp only [h1, h2, h3, ite_true, ite_false]; rfl
  by_cases h4 : i < 64
  · simp only [h1, h2, h3, h4, ite_true, ite_false]; rfl
  · simp only [h1, h2, h3, h4, ite_false]; rfl

/-- The right constants, as Go writes them. -/
theorem kR_go (i : Nat) :
    kR i = if i < 16 then W32 1352829926 else if i < 32 then W32 1548603684 else if i < 48 then
      W32 1836072691 else if i < 64 then W32 2053994217 else 0 := by
  unfold kR _root_.BtcLean.Ripemd160.rightConstant
  by_cases h1 : i < 16
  · simp only [h1, ite_true]; rfl
  by_cases h2 : i < 32
  · simp only [h1, h2, ite_true, ite_false]; rfl
  by_cases h3 : i < 48
  · simp only [h1, h2, h3, ite_true, ite_false]; rfl
  by_cases h4 : i < 64
  · simp only [h1, h2, h3, h4, ite_true, ite_false]; rfl
  · simp only [h1, h2, h3, h4, ite_false]; rfl

end Ripe

namespace RipeGo

open golang_org.x.crypto.ripemd160
open Ripe (St compress compressAll)

/-- **A digest's words `s`, buffer `x` and count `nx` after absorbing `m`**: the words are the
compression of `m`'s full blocks, and the buffer holds the rest of `m` (fewer than 64 bytes)
in its first `nx` bytes. -/
def absorbedHX [GooseExts] (s : GoArray w32 5) (x : List w8) (nx : w64) (m : List w8) : Prop :=
  s = crypto.sha1.stArr (compressAll Ripe.init m) ∧
  sint.Z nx = (m.length % 64 : Nat) ∧
  x.take (m.length % 64) = m.drop (64 * (m.length / 64))

/-- **`d` has absorbed the message `m`** (`absorbedHX`), and its `tc` is `m`'s length (mod
2^64, as Go's `uint64` counts it). -/
def absorbed [GooseExts] (d : digest) (m : List w8) : Prop :=
  absorbedHX d.s' d.x'.arr d.nx' m ∧ d.tc' = W64 m.length

/-- Appending fewer bytes than the buffer has room for keeps the invariant. -/
theorem absorbedHX_fill [GooseExts] (h : GoArray w32 5) (x : List w8) (nx : w64)
    (m c : List w8) (H : absorbedHX h x nx m) (hx : x.length = 64)
    (hc : m.length % 64 + c.length < 64) :
    absorbedHX h (x.take (m.length % 64) ++ (c ++ (x.drop (m.length % 64)).drop c.length))
      (nx + W64 (c.length : Int)) (m ++ c) := by
  obtain ⟨Hh, Hnx, Hx⟩ := H
  refine ⟨by rw [Ripe.compressAll_append_short _ _ _ hc]; exact Hh, ?_, ?_⟩
  · have : (m ++ c).length % 64 = m.length % 64 + c.length := by
      simp only [List.length_append]; omega
    rw [this]; word
  · have e1 : (m ++ c).length % 64 = m.length % 64 + c.length := by
      simp only [List.length_append]; omega
    have e2 : (m ++ c).length / 64 = m.length / 64 := by simp only [List.length_append]; omega
    have hr : (x.take (m.length % 64)).length = m.length % 64 := by simp; omega
    rw [e1, e2, List.take_append, hr, List.take_of_length_le (by omega),
      show m.length % 64 + c.length - m.length % 64 = c.length by omega,
      List.take_append, List.take_of_length_le (Nat.le_refl _), Nat.sub_self,
      List.take_zero, List.append_nil, List.drop_append_of_le_length (by omega), Hx]

/-- With `nx = 0`, `m` is a whole number of blocks. -/
theorem absorbedHX_mod0 [GooseExts] (h : GoArray w32 5) (x : List w8) (m : List w8)
    (H : absorbedHX h x (W64 0) m) : m.length % 64 = 0 := by
  have := H.2.1; simp only [show sint.Z (W64 0) = 0 from rfl] at this; omega

/-- Filling the buffer up to a block, which `_Block` then compresses, keeps the invariant. -/
theorem absorbedHX_fill_block [GooseExts] (hs : St) (x : List w8) (nx : w64) (m c : List w8)
    (H : absorbedHX (crypto.sha1.stArr hs) x nx m) (hc : c.length = 64 - m.length % 64)
    (x'' : List w8) :
    absorbedHX (crypto.sha1.stArr (compressAll hs (x.take (m.length % 64) ++ c))) x''
      (W64 0) (m ++ c) := by
  obtain ⟨Hh, Hnx, Hx⟩ := H
  have hs' : hs = compressAll Ripe.init m := crypto.sha1.stArr_inj _ _ Hh
  have hm : m ++ c = m.take (64 * (m.length / 64)) ++ (x.take (m.length % 64) ++ c) := by
    rw [Hx, ← List.append_assoc, List.take_append_drop]
  have hlen : (m ++ c).length % 64 = 0 := by simp only [List.length_append, hc]; omega
  have hca : compressAll Ripe.init (m ++ c) =
      compressAll hs (x.take (m.length % 64) ++ c) := by
    rw [hm, Ripe.compressAll_append _ _ _ (by simp; omega), ← Ripe.compressAll_take, ← hs']
  refine ⟨by rw [hca], ?_, ?_⟩
  · rw [hlen]; rfl
  · rw [hlen, List.take_zero]
    symm; apply List.drop_eq_nil_of_le; omega

/-- Compressing whole blocks into a digest with an empty buffer keeps the invariant. -/
theorem absorbedHX_blocks [GooseExts] (hs : St) (x : List w8) (m c : List w8)
    (H : absorbedHX (crypto.sha1.stArr hs) x (W64 0) m) (hc : c.length % 64 = 0) :
    absorbedHX (crypto.sha1.stArr (compressAll hs c)) x (W64 0) (m ++ c) := by
  have hm0 := absorbedHX_mod0 _ _ _ H
  obtain ⟨Hh, Hnx, Hx⟩ := H
  have hs' : hs = compressAll Ripe.init m := crypto.sha1.stArr_inj _ _ Hh
  have hlen : (m ++ c).length % 64 = 0 := by simp only [List.length_append]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Ripe.compressAll_append _ _ _ hm0, hs']
  · rw [hlen]; rfl
  · rw [hlen, List.take_zero]
    symm; apply List.drop_eq_nil_of_le; omega

/-- Copying the last bytes (fewer than a block) into an empty buffer keeps the invariant. -/
theorem absorbedHX_tail [GooseExts] (h : GoArray w32 5) (x : List w8) (m c : List w8)
    (n : w64) (H : absorbedHX h x (W64 0) m) (hc : c.length < 64)
    (hn : sint.Z n = (c.length : Int)) :
    absorbedHX h (c ++ x.drop c.length) n (m ++ c) := by
  have hm0 := absorbedHX_mod0 _ _ _ H
  obtain ⟨Hh, Hnx, Hx⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · rw [Ripe.compressAll_append_short _ _ _ (by omega)]; exact Hh
  · rw [hn]; simp only [List.length_append]; omega
  · have e1 : (m ++ c).length % 64 = c.length := by simp only [List.length_append]; omega
    have e2 : 64 * ((m ++ c).length / 64) = m.length := by
      simp only [List.length_append]; omega
    rw [e1, e2, List.take_left' rfl, List.drop_left]

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The four package tables `_n`, `_r`, `n_`, `r_` hold their initialisers' values,
read-only. -/
noncomputable def ripemdTables : IProp GF :=
  iprop(globalAddr _n ↦□ (array.mk 80 (Ripe.goN.map fun n : Nat => W64 (n : Int)) : GoArray w64 80)
      ∗
    globalAddr _r ↦□ (array.mk 80 (Ripe.goR.map fun n : Nat => W64 (n : Int)) : GoArray w64 80) ∗
    globalAddr n_ ↦□ (array.mk 80 (Ripe.goNp.map fun n : Nat => W64 (n : Int)) : GoArray w64 80) ∗
    globalAddr r_ ↦□ (array.mk 80 (Ripe.goRp.map fun n : Nat => W64 (n : Int)) : GoArray w64 80))

/-- `ripemdTables` is persistent. -/
instance ripemdTables_persistent : Persistent (ripemdTables (GF := GF)) := by
  unfold ripemdTables; infer_instance

/-- `_Block(md, p)` compresses `p`'s full 64-byte blocks into `md.s` and returns their total
length; it reads `p`, the tables and only `md`'s field `s`. -/
abbrev BlockSpec : Prop :=
  ∀ (md : Loc) (p : GoSlice) (dq : DFrac) (bs : List w8) (h : St),
    {{ (ripemdTables ∗
       typedPointsto (structFieldRef digest go!"s" md) (crypto.sha1.stArr h) (DFrac.own 1) ∗
       p ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! _Block)) (Val #md)) (Val #p))
    {{ RET #(W64 ((64 * (bs.length / 64) : Nat) : Int));
       typedPointsto (structFieldRef digest go!"s" md) (crypto.sha1.stArr (compressAll h bs))
         (DFrac.own 1) ∗
       p ↦*{dq} bs }}

/-- `d.Write(p)` of a digest that has absorbed `m` absorbs `p`, and returns `len(p)` and
`nil`. -/
abbrev WriteSpec : Prop :=
  ∀ (d : Loc) (v : digest) (m : List w8) (p : GoSlice) (dq : DFrac) (bs : List w8),
    absorbed v m →
    {{ (ripemdTables ∗ d ↦ v ∗ p ↦*{dq} bs : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType digest.ty @!! go!"Write")) (Val #p))
    {{ RET (PairV #(W64 (bs.length : Int)) #interface.nil);
        ∃ v' : digest, d ↦ v' ∗ ⌜absorbed v' (m ++ bs)⌝ ∗ p ↦*{dq} bs }}

/-- `d0.Sum(out[:0])` of a digest that has absorbed `m`, for a 20-byte array `out`, stores
the RIPEMD-160 digest of `m` in `out` (through `append`, within the slice's capacity) and
leaves `d0` unchanged. -/
abbrev SumSpec : Prop :=
  ∀ (d0 : Loc) (v : digest) (m : List w8) (out : Loc) (xs : List w8),
    absorbed v m → xs.length = 20 →
    {{ (ripemdTables ∗ d0 ↦ v ∗ out ↦ (array.mk 20 xs : GoArray w8 20) : IProp GF) }}
      (App (Val (d0 @!! go.GoType.PointerType digest.ty @!! go!"Sum"))
        (Val #(slice.mk out (W64 0) (W64 20))))
    {{ (r : GoSlice), RET #r;
        d0 ↦ v ∗ out ↦ (array.mk 20 (Ripe.ripemd160 m) : GoArray w8 20) }}

end specs

/-- **The code assumptions of the RIPEMD-160 proofs**: Goose's translations of
`x/crypto/ripemd160` and of scriptcrypto's `Ripemd160` are the code that runs. These are the
`FuncUnfold`/`MethodUnfold` and type facts every proved body is taken with, bundled. -/
structure Ripemd160Code [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `ripemd160.New` unfolds to its body. -/
  new_unfold : FuncUnfold New [] New.impl
  /-- `ripemd160._Block` unfolds to its body. -/
  block_unfold : FuncUnfold _Block [] _Block.impl
  /-- `scriptcrypto.Ripemd160` unfolds to its body. -/
  wrapper_unfold : FuncUnfold github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.Ripemd160
      []
    github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto.Ripemd160.impl
  /-- The `digest` type's facts and method bodies. -/
  digest_type : digest.TypeAssumptions
  /-- The `hash.Hash` interface type's facts. -/
  hash_type : hash.Hash.TypeAssumptions
  /-- `math/bits` (for `RotateLeft32`). -/
  bits : math.bits.Assumptions

end RipeGo
end TxscriptHash
end Perennial
