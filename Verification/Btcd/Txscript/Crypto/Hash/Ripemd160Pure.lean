import BtcLean.Crypto.Ripemd160
import Txscript.Crypto.Hash.GoStd
import Txscript.Crypto.Hash.Sha1Equiv

/-!
  # RIPEMD-160 over Go words, and its equality with `BtcLean.Ripemd160`

  `Ripe.ripemd160` is RIPEMD-160 written over Go's `w8`/`w32` bit-vectors
  in the shape of `golang.org/x/crypto/ripemd160`: the block's
  little-endian words (`words`, Go's `x`), one step of both lines per index
  as Go's loop body computes it (`step`), the combination of the two lines
  into the chaining state in Go's order (`compress`), the fold over a
  message's full blocks (`compressAll`), Go's padding (`pad`: `0x80`, zeros,
  the 64-bit little-endian bit length) and the little-endian digest bytes.
  The tables (`nL`, `nR`, `rL`, `rR`) and constants are read from
  `BtcLean.Ripemd160`; `goN`, `goR`, `goNp`, `goRp` are the four Go tables
  `_n`, `_r`, `n_`, `r_` as written in `ripemd160block.go`, and
  `goTables_eq` checks they are BtcLean's.

  `ripemd160_bv` proves `BtcLean.Ripemd160.ripemd160`, as Go bytes, equal to
  `Ripe.ripemd160` of the message's Go bytes, on every byte string, by the
  same route as `Sha1Bridge.sha1_bv`: padding, word packing, each step,
  the compression (`List.foldl_hom`), the fold over blocks, the digest.

  Checked claims:
  * `goTables_eq`, `nL_lt`, `nR_lt`, `rL_pos`, `rL_lt`, `rR_pos`, `rR_lt`:
    the Go tables are BtcLean's; the message-word indices are below 16 and
    the rotations in `[1, 31]`.
  * `rotl_bv`, `leWord_bv`, `step_bv`, `compress_bv`, `pad_bv`,
    `toWords_bv`, `stateBytes_bv`: the pieces agree.
  * `ripemd160_bv`: `(BtcLean.Ripemd160.ripemd160 msg).map UInt8.toBitVec =
    Ripe.ripemd160 (msg.map UInt8.toBitVec)`.
-/

namespace Perennial
namespace TxscriptHash
namespace Ripe

open _root_.BtcLean

/-- A five-word chaining state, as Go words. -/
abbrev St := w32 × w32 × w32 × w32 × w32

/-- Go's table `_n` (`ripemd160block.go`): the left line's message-word order. -/
def goN : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

/-- Go's table `_r`: the left line's rotation amounts. -/
def goR : List Nat := [
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

/-- Go's table `n_`: the right line's message-word order. -/
def goNp : List Nat := [
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

/-- Go's table `r_`: the right line's rotation amounts. -/
def goRp : List Nat := [
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

/-- The four Go tables are BtcLean's (`leftOrder`, `leftShift`, `rightOrder`,
`rightShift`). -/
theorem goTables_eq :
    goN = Ripemd160.leftOrder.toList ∧ goR = Ripemd160.leftShift.toList.map UInt32.toNat ∧
      goNp = Ripemd160.rightOrder.toList ∧
      goRp = Ripemd160.rightShift.toList.map UInt32.toNat := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> decide

/-- The left line's message-word index of step `j`. -/
def nL (j : Nat) : Nat := Ripemd160.leftOrder[j]!
/-- The right line's message-word index of step `j`. -/
def nR (j : Nat) : Nat := Ripemd160.rightOrder[j]!
/-- The left line's rotation of step `j`. -/
def rL (j : Nat) : Nat := (Ripemd160.leftShift[j]!).toNat
/-- The right line's rotation of step `j`. -/
def rR (j : Nat) : Nat := (Ripemd160.rightShift[j]!).toNat

/-- Every element of a list satisfying a decided test satisfies it at every index. -/
theorem all_getElem! {α : Type} [Inhabited α] (l : List α) (p : α → Bool)
    (h : l.all p = true) (j : Nat) (hj : j < l.length) : p l[j]! = true := by
  rw [List.all_eq_true] at h
  rw [getElem!_pos l j hj]
  exact h _ (List.getElem_mem hj)

/-- The left message-word indices are below 16. -/
theorem nL_lt (j : Nat) (hj : j < 80) : nL j < 16 := by
  have := all_getElem! Ripemd160.leftOrder.toList (· < 16) (by decide) j
    (by rw [Array.length_toList, show Ripemd160.leftOrder.size = 80 from rfl]; omega)
  simpa [nL, getElem!_def] using this

/-- The right message-word indices are below 16. -/
theorem nR_lt (j : Nat) (hj : j < 80) : nR j < 16 := by
  have := all_getElem! Ripemd160.rightOrder.toList (· < 16) (by decide) j
    (by rw [Array.length_toList, show Ripemd160.rightOrder.size = 80 from rfl]; omega)
  simpa [nR, getElem!_def] using this

/-- The left rotations are in `[1, 31]`. -/
theorem rL_bounds (j : Nat) (hj : j < 80) : 0 < rL j ∧ rL j < 32 := by
  have := all_getElem! Ripemd160.leftShift.toList (fun n => 0 < n.toNat && n.toNat < 32)
    (by decide) j
    (by rw [Array.length_toList, show Ripemd160.leftShift.size = 80 from rfl]; omega)
  simpa [rL, getElem!_def] using this

/-- The right rotations are in `[1, 31]`. -/
theorem rR_bounds (j : Nat) (hj : j < 80) : 0 < rR j ∧ rR j < 32 := by
  have := all_getElem! Ripemd160.rightShift.toList (fun n => 0 < n.toNat && n.toNat < 32)
    (by decide) j
    (by rw [Array.length_toList, show Ripemd160.rightShift.size = 80 from rfl]; omega)
  simpa [rR, getElem!_def] using this

/-- The nonlinear function of step `j`, by blocks of 16 steps. -/
def f (j : Nat) (x y z : w32) : w32 :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| (~~~x &&& z)
  else if j < 48 then (x ||| ~~~y) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& ~~~z)
  else x ^^^ (y ||| ~~~z)

/-- The left line's constant of step `j`. -/
def kL (j : Nat) : w32 := (Ripemd160.leftConstant j).toBitVec
/-- The right line's constant of step `j`. -/
def kR (j : Nat) : w32 := (Ripemd160.rightConstant j).toBitVec

/-- The little-endian word of the four bytes at `i` (Go's `x[i]`). -/
def le32At (l : List w8) (i : Nat) : w32 := leToU32 ((l.drop i).take 4)

/-- A block's 16 little-endian words. -/
def words (blk : List w8) : List w32 := (List.range 16).map fun i => le32At blk (4 * i)

/-- One step of both lines, as Go's loop body: the left line
`a, b, c, d, e = e, rotl(a + f + x[n] + K, r) + e, b, rotl(c, 10), d`, and the
right line likewise with `f` of `79 - j`. -/
def step (X : List w32) (s : St × St) (j : Nat) : St × St :=
  ((s.1.2.2.2.2,
    (s.1.1 + f j s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 + X[nL j]! + kL j).rotateLeft (rL j) +
      s.1.2.2.2.2,
    s.1.2.1, s.1.2.2.1.rotateLeft 10, s.1.2.2.2.1),
   (s.2.2.2.2.2,
    (s.2.1 + f (79 - j) s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 + X[nR j]! + kR j).rotateLeft (rR j) +
      s.2.2.2.2.2,
    s.2.2.1, s.2.2.2.1.rotateLeft 10, s.2.2.2.2.1))

/-- Go's combination of the two lines into the chaining state `h`:
`dd + (c + h1), h2 + d + ee, h3 + e + aa, h4 + a + bb, h0 + b + cc`. -/
def combine (h : St) (r : St × St) : St :=
  (r.2.2.2.2.1 + (r.1.2.2.1 + h.2.1), h.2.2.1 + r.1.2.2.2.1 + r.2.2.2.2.2,
    h.2.2.2.1 + r.1.2.2.2.2 + r.2.1, h.2.2.2.2 + r.1.1 + r.2.2.1, h.1 + r.1.2.1 + r.2.2.2.1)

/-- The compression of one 64-byte block. -/
def compress (h : St) (blk : List w8) : St :=
  combine h ((List.range 80).foldl (step (words blk)) (h, h))

/-- The compression of a message's full 64-byte blocks, in order. -/
def compressAll (h : St) (m : List w8) : St :=
  (List.range (m.length / 64)).foldl (fun h i => compress h ((m.drop (64 * i)).take 64)) h

/-- The initial chaining value. -/
def init : St :=
  (BitVec.ofNat 32 0x67452301, BitVec.ofNat 32 0xEFCDAB89, BitVec.ofNat 32 0x98BADCFE,
    BitVec.ofNat 32 0x10325476, BitVec.ofNat 32 0xC3D2E1F0)

/-- The 8 little-endian bytes of a 64-bit word. -/
def le64 (x : w64) : List w8 := (List.range 8).map fun i => BitVec.ofNat 8 (x.toNat / 2 ^ (8 * i))

/-- The 4 little-endian bytes of a 32-bit word. -/
def le32 (x : w32) : List w8 :=
  [BitVec.ofNat 8 x.toNat, BitVec.ofNat 8 (x.toNat / 2 ^ 8), BitVec.ofNat 8 (x.toNat / 2 ^ 16),
    BitVec.ofNat 8 (x.toNat / 2 ^ 24)]

/-- RIPEMD-160's padding: `0x80`, zeros to 56 bytes mod 64, the 64-bit little-endian bit
length. -/
def pad (m : List w8) : List w8 :=
  m ++ [BitVec.ofNat 8 0x80] ++ List.replicate ((119 - m.length % 64) % 64) (BitVec.ofNat 8 0) ++
    le64 (BitVec.ofNat 64 (m.length * 8))

/-- The digest bytes of a chaining state. -/
def digestBytes (h : St) : List w8 :=
  le32 h.1 ++ le32 h.2.1 ++ le32 h.2.2.1 ++ le32 h.2.2.2.1 ++ le32 h.2.2.2.2

/-- RIPEMD-160 of Go bytes. -/
def ripemd160 (m : List w8) : List w8 := digestBytes (compressAll init (pad m))

/-! ### The bridge to `BtcLean.Ripemd160` -/

/-- `rotl x n` is the bit-vector rotation by `n`, for `n` in `[1, 31]`. -/
theorem rotl_bv (x n : UInt32) (h0 : 0 < n.toNat) (h1 : n.toNat < 32) :
    (Ripemd160.rotl x n).toBitVec = x.toBitVec.rotateLeft n.toNat := by
  simp only [Ripemd160.rotl, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, BitVec.rotateLeft_def, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq']
  have e1 : (n.toBitVec % 32).toNat = n.toNat % 32 := by
    rw [BitVec.toNat_umod]; rfl
  have e2 : ((32 - n).toBitVec % 32).toNat = 32 - n.toNat % 32 := by
    rw [BitVec.toNat_umod, UInt32.toBitVec_sub, BitVec.toNat_sub]
    simp
    omega
  rw [e1, e2]

/-- `rotl x 10` is the bit-vector rotation by 10. -/
theorem rotl10_bv (x : UInt32) : (Ripemd160.rotl x 10).toBitVec = x.toBitVec.rotateLeft 10 :=
  rotl_bv x 10 (by decide) (by decide)

/-- BtcLean's round function is `f`. -/
theorem roundFunction_bv (j : Nat) (x y z : UInt32) :
    (Ripemd160.roundFunction j x y z).toBitVec = f j x.toBitVec y.toBitVec z.toBitVec := by
  unfold Ripemd160.roundFunction f
  by_cases h1 : j < 16
  · simp [h1]
  by_cases h2 : j < 32
  · simp [h1, h2]
  by_cases h3 : j < 48
  · simp [h1, h2, h3]
  by_cases h4 : j < 64
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3, h4]

/-- Go's `uint32(b)` of a byte is `UInt8.toUInt32`. -/
theorem w32_of_u8 (b : UInt8) : W32 (uint.Z b.toBitVec) = b.toUInt32.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [W32, uint.Z]

/-- BtcLean's little-endian word of four bytes is `leToU32` of their Go bytes. -/
theorem leWord_bv (b0 b1 b2 b3 : UInt8) : (Ripemd160.leWord b0 b1 b2 b3).toBitVec =
    leToU32 [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec] := by
  rw [leToU32_4]
  simp only [w32_of_u8, Ripemd160.leWord, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
  rfl

/-- A ten-word BtcLean loop state, as two Go states. -/
def tup (x : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
    UInt32) : St × St :=
  ((x.1.toBitVec, x.2.1.toBitVec, x.2.2.1.toBitVec, x.2.2.2.1.toBitVec, x.2.2.2.2.1.toBitVec),
   (x.2.2.2.2.2.1.toBitVec, x.2.2.2.2.2.2.1.toBitVec, x.2.2.2.2.2.2.2.1.toBitVec,
    x.2.2.2.2.2.2.2.2.1.toBitVec, x.2.2.2.2.2.2.2.2.2.toBitVec))

/-- One step of BtcLean's compression loop over the block `B`, as `compress` computes it. -/
def btcStep (B : Array UInt32)
    (b : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32)
    (a : Nat) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  (b.2.2.2.2.1,
    Ripemd160.rotl (b.1 + Ripemd160.roundFunction a b.2.1 b.2.2.1 b.2.2.2.1 +
      B[Ripemd160.leftOrder[a]!]! + Ripemd160.leftConstant a) Ripemd160.leftShift[a]! +
      b.2.2.2.2.1,
    b.2.1, Ripemd160.rotl b.2.2.1 10, b.2.2.2.1,
    b.2.2.2.2.2.2.2.2.2,
    Ripemd160.rotl (b.2.2.2.2.2.1 + Ripemd160.roundFunction (79 - a) b.2.2.2.2.2.2.1
      b.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2.1 + B[Ripemd160.rightOrder[a]!]! +
      Ripemd160.rightConstant a) Ripemd160.rightShift[a]! + b.2.2.2.2.2.2.2.2.2,
    b.2.2.2.2.2.2.1, Ripemd160.rotl b.2.2.2.2.2.2.2.1 10, b.2.2.2.2.2.2.2.2.1)

/-- BtcLean's `compress` is the fold of `btcStep`, combined into the state. -/
theorem compress_unfold (s B : Array UInt32) : Ripemd160.compress s B =
    let F := (List.range' 0 80).foldl (btcStep B)
      (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[0]!, s[1]!, s[2]!, s[3]!, s[4]!)
    #[s[1]! + F.2.2.1 + F.2.2.2.2.2.2.2.2.1, s[2]! + F.2.2.2.1 + F.2.2.2.2.2.2.2.2.2,
      s[3]! + F.2.2.2.2.1 + F.2.2.2.2.2.1, s[4]! + F.1 + F.2.2.2.2.2.2.1,
      s[0]! + F.2.1 + F.2.2.2.2.2.2.2.1] := by
  delta btcStep
  simp only [Ripemd160.compress, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Id.run, pure_bind, Nat.reduceSub, Nat.reduceAdd,
    Nat.reduceDiv]
  rfl

/-- `List.foldl_hom`, for the elements of the list only. -/
theorem foldl_hom_mem {α β γ : Type} (f : α → β) (g₁ : α → γ → α) (g₂ : β → γ → β)
    (l : List γ) (init : α) (H : ∀ x y, y ∈ l → g₂ (f x) y = f (g₁ x y)) :
    l.foldl g₂ (f init) = f (l.foldl g₁ init) := by
  induction l generalizing init with
  | nil => rfl
  | cons y l ih =>
    simp only [List.foldl_cons]
    rw [H init y List.mem_cons_self, ih]
    intro x z hz; exact H x z (List.mem_cons_of_mem _ hz)

/-- One BtcLean step is one Go step, for the step indices `j < 80` and a block whose words
are `X` at the indices below 16. -/
theorem step_bv (B : Array UInt32) (X : List w32)
    (hX : ∀ i, i < 16 → (B[i]!).toBitVec = X[i]!)
    (x : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32)
    (j : Nat) (hj : j < 80) : step X (tup x) j = tup (btcStep B x j) := by
  obtain ⟨a, b, c, d, e, a', b', c', d', e'⟩ := x
  have hL := rL_bounds j hj
  have hR := rR_bounds j hj
  simp only [step, tup, btcStep, UInt32.toBitVec_add, roundFunction_bv, rotl10_bv,
    rotl_bv _ _ hL.1 hL.2, rotl_bv _ _ hR.1 hR.2, rL, rR, kL, kR]
  rw [← hX (nL j) (nL_lt j hj), ← hX (nR j) (nR_lt j hj)]
  rfl

/-- A BtcLean state's first five words, as a Go state. -/
def stOf (s : Array UInt32) : St :=
  (s[0]!.toBitVec, s[1]!.toBitVec, s[2]!.toBitVec, s[3]!.toBitVec, s[4]!.toBitVec)

/-- With the block's words the little-endian words of `blk`, BtcLean's compression of a state
is `compress` of the converted state. -/
theorem compress_bv (s B : Array UInt32) (blk : List w8)
    (hB : ∀ i, i < 16 → (B[i]!).toBitVec = le32At blk (4 * i)) :
    stOf (Ripemd160.compress s B) = compress (stOf s) blk := by
  have hX : ∀ i, i < 16 → (B[i]!).toBitVec = (words blk)[i]! := by
    intro i hi
    rw [hB i hi, words, getElem!_pos _ i (by simp; omega)]
    simp
  have hfold := foldl_hom_mem tup (btcStep B) (step (words blk)) (List.range' 0 80)
    (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[0]!, s[1]!, s[2]!, s[3]!, s[4]!)
    (fun x y hy => step_bv B _ hX x y (by simp at hy; omega))
  rw [compress_unfold]
  simp only [compress, combine]
  rw [List.range_eq_range', show (stOf s, stOf s) = tup (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!,
    s[0]!, s[1]!, s[2]!, s[3]!, s[4]!) from rfl, hfold]
  simp only [stOf, tup]
  simp only [UInt32.toBitVec_add, List.getElem!_toArray, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Prod.mk.injEq, and_true]
  ac_rfl

/-- The little-endian bytes of a `UInt32`, as Go bytes, are `le32` of its bit-vector. -/
theorem leWordBytes_bv (w : UInt32) :
    (Ripemd160.leWordBytes w).map UInt8.toBitVec = le32 w.toBitVec := by
  simp only [Ripemd160.leWordBytes, le32, List.map_cons, List.map_nil, List.cons.injEq,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.shiftRight_eq_div_pow]

/-- The reversed big-endian bytes of a `UInt64`, as Go bytes, are `le64` of its bit-vector. -/
theorem word64Bytes_rev_bv (w : UInt64) :
    (Sha256.word64Bytes w).reverse.map UInt8.toBitVec = le64 w.toBitVec := by
  simp only [Sha256.word64Bytes, le64, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.range_succ, List.range_zero,
    List.singleton_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Nat.shiftRight_eq_div_pow]

/-- BtcLean's padding, as Go bytes, is `pad` of the message's Go bytes. -/
theorem pad_bv (msg : List UInt8) :
    (Ripemd160.pad msg).map UInt8.toBitVec = pad (msg.map UInt8.toBitVec) := by
  simp only [Ripemd160.pad, pad, List.map_append, List.map_cons, List.map_replicate,
    word64Bytes_rev_bv, List.length_map, List.append_assoc, List.cons_append]
  have h : (64 - (msg.length + 9) % 64) % 64 = (119 - msg.length % 64) % 64 := by omega
  rw [h]
  rfl

/-- Pushing `f i` for each `i` of `l` appends the mapped list. -/
theorem foldl_push_eq {α : Type} (g : Nat → α) (a : Array α) (l : List Nat) :
    l.foldl (fun ws i => ws.push (g i)) a = a ++ (l.map g).toArray := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]

/-- `Ripemd160.toWords` is the map of `leWord` over the word indices. -/
theorem toWords_unfold (bytes : Array UInt8) : Ripemd160.toWords bytes =
    ((List.range' 0 (bytes.size / 4)).map fun i =>
      Ripemd160.leWord bytes[4 * i]! bytes[4 * i + 1]! bytes[4 * i + 2]!
        bytes[4 * i + 3]!).toArray := by
  simp only [Ripemd160.toWords, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Id.run, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [foldl_push_eq]
  simp only [Array.mkEmpty_eq, Array.empty_append]
  rfl

/-- The four bytes of `l` at `i`, as `le32At` reads them. -/
theorem le32At_eq (l : List w8) (i : Nat) (w0 w1 w2 w3 : w8) (h0 : l[i]? = some w0)
    (h1 : l[i + 1]? = some w1) (h2 : l[i + 2]? = some w2) (h3 : l[i + 3]? = some w3) :
    le32At l i = leToU32 [w0, w1, w2, w3] := by
  have : (l.drop i).take 4 = [w0, w1, w2, w3] := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take, List.getElem?_drop]
    rcases j with _ | _ | _ | _ | j
    · simpa using h0
    · simpa [Nat.add_comm] using h1
    · simpa [Nat.add_comm] using h2
    · simpa [Nat.add_comm] using h3
    · simp only [show ¬ (j + 1 + 1 + 1 + 1 < 4) by omega, if_false]; simp
  simp only [le32At, this]

/-- `le32At` past the end of the bytes is `0`. -/
theorem le32At_nil_drop (l : List w8) (i : Nat) (h : l.length ≤ i) : le32At l i = 0 := by
  simp only [le32At, List.drop_eq_nil_of_le h, List.take_nil]
  rfl

/-- For bytes of a length divisible by 4, the `k`-th BtcLean word is `le32At` of the Go bytes
at `4 * k`, at every index. -/
theorem toWords_bv (bytes : Array UInt8) (h4 : bytes.size % 4 = 0) (k : Nat) :
    ((Ripemd160.toWords bytes)[k]!).toBitVec =
      le32At (bytes.toList.map UInt8.toBitVec) (4 * k) := by
  rw [toWords_unfold]
  by_cases hk : k < bytes.size / 4
  · rw [getElem!_pos _ k (by simp; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.zero_add,
      Nat.one_mul]
    rw [leWord_bv]
    symm
    have hb : ∀ i, i < bytes.size →
        (bytes.toList.map UInt8.toBitVec)[i]? = some (bytes[i]!).toBitVec := by
      intro i hi; simp [hi]
    exact le32At_eq _ _ _ _ _ _ (hb (4 * k) (by omega)) (hb (4 * k + 1) (by omega))
      (hb (4 * k + 2) (by omega)) (hb (4 * k + 3) (by omega))
  · rw [getElem!_neg _ k (by simp; omega), le32At_nil_drop _ _ (by simp; omega)]; rfl

/-- The `b`-th 16-word block of a word array, as `ripemd160State` builds it. -/
def blockOf (W : Array UInt32) (b : Nat) : Array UInt32 :=
  (List.range' 0 16).foldl (fun blk j => blk.set! j W[16 * b + j]!) (Array.replicate 16 0)

set_option maxRecDepth 20000 in
/-- `ripemd160State` is the fold of `compress` over the blocks of the padded words. -/
theorem ripemd160State_unfold (msg : List UInt8) : Ripemd160.ripemd160State msg =
    let W := Ripemd160.toWords (Ripemd160.pad msg).toArray
    (List.range' 0 (W.size / 16)).foldl (fun st b => Ripemd160.compress st (blockOf W b))
      Ripemd160.initialHash := by
  simp only [Ripemd160.ripemd160State, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl, Id.run, pure_bind, Nat.reduceSub,
    Nat.reduceAdd, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- The `j`-th word of the `b`-th block is the `(16 * b + j)`-th word. -/
theorem blockOf_bv (W : Array UInt32) (b j : Nat) (hj : j < 16) :
    ((blockOf W b)[j]!).toBitVec = (W[16 * b + j]!).toBitVec :=
  (Sha1Bridge.foldl_set_spec (fun _ j => W[16 * b + j]!) (fun j => (W[16 * b + j]!).toBitVec)
    16 16 0 (Array.replicate 16 0) (by simp) (by omega) (by intro t ht; omega)
    (by intro _ _ _ _ _ _; rfl)).2 j hj

/-- The `j`-th word of the `b`-th 64-byte block is the `(16 * b + j)`-th word. -/
theorem le32At_block (P : List w8) (b j : Nat) (hj : j < 16) :
    le32At ((P.drop (64 * b)).take 64) (4 * j) = le32At P (4 * (16 * b + j)) := by
  simp only [le32At, List.drop_take, List.take_take, List.drop_drop]
  congr 3
  · omega
  · omega

/-- BtcLean's initial state is `init`. -/
theorem initialHash_bv : stOf Ripemd160.initialHash = init := rfl

/-- The digest bytes of a state, as Go bytes, are `digestBytes` of its five words. -/
theorem stateBytes_bv (s : Array UInt32) :
    (Ripemd160.stateBytes s).map UInt8.toBitVec = digestBytes (stOf s) := by
  simp only [Ripemd160.stateBytes, List.map_append, leWordBytes_bv, stOf, digestBytes]

/-- **BtcLean's RIPEMD-160 is `Ripe.ripemd160`**: on every byte string,
`BtcLean.Ripemd160.ripemd160`, as Go bytes, is `Ripe.ripemd160` of the message's Go
bytes. -/
theorem ripemd160_bv (msg : List UInt8) :
    (Ripemd160.ripemd160 msg).map UInt8.toBitVec = ripemd160 (msg.map UInt8.toBitVec) := by
  have hP := pad_bv msg
  have hlen : (Ripemd160.pad msg).length % 64 = 0 := by
    simp [Ripemd160.pad, Sha256.word64Bytes]; omega
  rw [Ripemd160.ripemd160, stateBytes_bv, ripemd160State_unfold]
  dsimp only
  generalize hW : Ripemd160.toWords (Ripemd160.pad msg).toArray = W
  have hWsize : W.size = (Ripemd160.pad msg).length / 4 := by
    rw [← hW, toWords_unfold]; simp
  have hwords : ∀ k, (W[k]!).toBitVec =
      le32At ((Ripemd160.pad msg).map UInt8.toBitVec) (4 * k) := by
    intro k
    rw [← hW, toWords_bv _ (by simp; omega)]
  have hfold := List.foldl_hom stOf
    (g₁ := fun st b => Ripemd160.compress st (blockOf W b))
    (g₂ := fun h i => compress h
      ((((Ripemd160.pad msg).map UInt8.toBitVec).drop (64 * i)).take 64))
    (l := List.range' 0 (W.size / 16)) (init := Ripemd160.initialHash) (by
      intro x y
      symm
      apply compress_bv
      intro j hj
      rw [blockOf_bv _ _ _ hj, hwords, le32At_block _ _ _ hj])
  simp only [ripemd160, compressAll]
  rw [← hP, List.range_eq_range', ← initialHash_bv, List.length_map,
    show (Ripemd160.pad msg).length / 64 = W.size / 16 by rw [hWsize]; omega, hfold]

end Ripe
end TxscriptHash
end Perennial
