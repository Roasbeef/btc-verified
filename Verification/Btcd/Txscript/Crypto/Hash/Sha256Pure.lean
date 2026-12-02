import Txscript.Crypto.Hash.Sha1Pure

/-!
  # SHA-256 over Go words, in the shape of Go's `blockGeneric`

  FIPS 180-4 SHA-256 written over Go's `w8`/`w32` bit-vectors, in the shape
  in which `crypto/internal/fips140/sha256` computes it, so that the proofs
  of the Go code (`Sha256Block.lean`, `Sha256Digest.lean`) state their
  results against it without any arithmetic reshuffling:

  * the message schedule `sched` is the recursive form of Go's `w[i]`:
    the big-endian words of the block (`crypto.sha1.be32At`, shared with
    SHA-1), then `σ1(w[i-2]) + w[i-7] + σ0(w[i-15]) + w[i-16]`, with the
    rotations as Go's `bits.RotateLeft32` by a negative amount computes them
    (a left rotation by `32 - n`);
  * `round` is one iteration of Go's round loop on the eight working
    variables (`St`), with the round constants `goK` as Go's `_K` lists them;
  * `compress`, `compressAll` (the full 64-byte blocks of a message, as
    `blockGeneric` processes them) and `sha256` (the padding is SHA-1's,
    `crypto.sha1.pad`, which FIPS 180-4 shares between the two hashes).

  `Sha256Equiv.lean` proves `sha256` equal to `BtcLean.Sha256.sha256`.

  Checked claims:
  * `compressAll_cons_block`, `compressAll_short`, `compressAll_append`,
    `compressAll_take`, `compressAll_take_succ`, `compressAll_append_short`:
    the compression of a message is the compression of its full blocks, in
    order.
  * `sched_lt`, `sched_ge`: the two cases of the schedule.
  * `compress_eq`: `compress` is the fold of the 64 rounds, then the
    addition.
-/

namespace Perennial
namespace TxscriptHash
namespace S256

open crypto.sha1 (be32At bytes32 pad)

/-- The 64 round constants, as `_K` in Go's `sha256block.go` lists them. -/
def goK : List w32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight working variables (and the eight chaining words) of SHA-256. -/
structure St where
  /-- `a`, or `h0`. -/
  a : w32
  /-- `b`, or `h1`. -/
  b : w32
  /-- `c`, or `h2`. -/
  c : w32
  /-- `d`, or `h3`. -/
  d : w32
  /-- `e`, or `h4`. -/
  e : w32
  /-- `f`, or `h5`. -/
  f : w32
  /-- `g`, or `h6`. -/
  g : w32
  /-- `h`, or `h7`. -/
  h : w32

/-- `σ0`, as Go computes it from `w[i-15]`: rotations right by 7 and 18 (left by 25 and
14), and a shift right by 3. -/
def sig0 (x : w32) : w32 := x.rotateLeft 25 ^^^ x.rotateLeft 14 ^^^ x >>> 3

/-- `σ1`, as Go computes it from `w[i-2]`: rotations right by 17 and 19 (left by 15 and
13), and a shift right by 10. -/
def sig1 (x : w32) : w32 := x.rotateLeft 15 ^^^ x.rotateLeft 13 ^^^ x >>> 10

/-- `Σ0`: rotations right by 2, 13 and 22 (left by 30, 19 and 10). -/
def bsig0 (x : w32) : w32 := x.rotateLeft 30 ^^^ x.rotateLeft 19 ^^^ x.rotateLeft 10

/-- `Σ1`: rotations right by 6, 11 and 25 (left by 26, 21 and 7). -/
def bsig1 (x : w32) : w32 := x.rotateLeft 26 ^^^ x.rotateLeft 21 ^^^ x.rotateLeft 7

/-- `Ch`. -/
def ch (e f g : w32) : w32 := (e &&& f) ^^^ (~~~e &&& g)

/-- `Maj`. -/
def maj (a b c : w32) : w32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- The message schedule of a block, recursively: Go's `w[t]`. -/
def sched (blk : List w8) : Nat → w32
  | t => if t < 16 then be32At blk (4 * t) else
      sig1 (sched blk (t - 2)) + sched blk (t - 7) + sig0 (sched blk (t - 15)) +
        sched blk (t - 16)
termination_by t => t
decreasing_by all_goals omega

theorem sched_lt (blk : List w8) (t : Nat) (h : t < 16) : sched blk t = be32At blk (4 * t) := by
  rw [sched]; simp [h]

theorem sched_ge (blk : List w8) (t : Nat) (h : 16 ≤ t) : sched blk t =
    sig1 (sched blk (t - 2)) + sched blk (t - 7) + sig0 (sched blk (t - 15)) +
      sched blk (t - 16) := by
  rw [sched]; simp [show ¬ t < 16 by omega]

/-- Round `i` of the compression of `blk`, as Go's loop body computes it:
`t1 := h + Σ1(e) + Ch(e, f, g) + K[i] + w[i]`, `t2 := Σ0(a) + Maj(a, b, c)`, then the
shift of the working variables. -/
def round (blk : List w8) (s : St) (i : Nat) : St :=
  let t1 := s.h + bsig1 s.e + ch s.e s.f s.g + goK[i]! + sched blk i
  let t2 := bsig0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The compression of one block into the chaining words: 64 rounds, then the addition. -/
def compress (h : St) (blk : List w8) : St :=
  let r := (List.range 64).foldl (round blk) h
  ⟨h.a + r.a, h.b + r.b, h.c + r.c, h.d + r.d, h.e + r.e, h.f + r.f, h.g + r.g, h.h + r.h⟩

/-- The initial chaining words (Go's `init0` … `init7`). -/
def init : St :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB,
    0x5BE0CD19⟩

attribute [local irreducible] compress in
/-- The full 64-byte blocks of `m` compressed into `h`, in order. -/
def compressAll (h : St) (m : List w8) : St :=
  (List.range (m.length / 64)).foldl (fun h i => compress h ((m.drop (64 * i)).take 64)) h

/-- The 32 digest bytes of the chaining words: each word big-endian, in order. -/
def digestBytes (s : St) : List w8 :=
  bytes32 s.a ++ bytes32 s.b ++ bytes32 s.c ++ bytes32 s.d ++ bytes32 s.e ++ bytes32 s.f ++
    bytes32 s.g ++ bytes32 s.h

/-- SHA-256 of a message of Go bytes. -/
def sha256 (m : List w8) : List w8 := digestBytes (compressAll init (pad m))

/-- `compress` is the fold of the 64 rounds, then the addition. -/
theorem compress_eq (h : St) (blk : List w8) (r : St)
    (H : (List.range 64).foldl (round blk) h = r) :
    compress h blk =
      ⟨h.a + r.a, h.b + r.b, h.c + r.c, h.d + r.d, h.e + r.e, h.f + r.f, h.g + r.g,
        h.h + r.h⟩ := by
  simp only [compress, H]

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

end S256
end TxscriptHash
end Perennial
