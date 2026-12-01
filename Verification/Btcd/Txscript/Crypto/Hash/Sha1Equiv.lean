import BtcLean.Crypto.Sha1
import Txscript.Crypto.Hash.Sha1Base

/-!
  # BtcLean's SHA-1 is Perennial's

  Two pure definitions of FIPS 180-4 SHA-1: `BtcLean.Sha1.sha1`
  (`BtcLean/Crypto/Sha1.lean`, over `UInt8`/`UInt32`, with imperative loops
  and the padding and word packing it shares with SHA-256) and Perennial's
  `crypto.sha1.sha1` (`Sha1Pure.lean`, over Go's `w8`/`w32` bit-vectors, the
  function Perennial's proof of Go's `crypto/sha1.Sum` is stated against).
  `sha1_bv` proves them equal on every byte string, with no evaluation on
  concrete data: the paddings agree (`pad_bv`); the message words agree
  (`toWords_bv`, `blockOf_bv`, `be32At_block`); the schedules agree at every
  index (`schedule_bv`, by the set-fold invariant `foldl_set_spec` against
  Perennial's recursive `sched`); each round agrees (`round_bv`), hence the
  compression (`compress_bv`, by `List.foldl_hom`); the initial states agree
  (`initialHash_bv`); and the digest bytes agree (`stateBytes_bv`).

  Checked claims:
  * `pad_bv`, `word64Bytes_bv`, `wordBytes_bv`, `beWord_bv`: padding and
    word/byte conversions agree.
  * `schedule_bv`, `round_bv`, `compress_bv`: the compression functions agree.
  * `toWords_bv`, `sha1State_unfold`, `stateBytes_bv`, `initialHash_bv`.
  * `sha1_bv`: `(BtcLean.Sha1.sha1 msg).map UInt8.toBitVec =
    crypto.sha1.sha1 (msg.map UInt8.toBitVec)`.
-/

namespace Perennial
namespace TxscriptHash
namespace Sha1Bridge

open _root_.BtcLean

/-- The big-endian bytes of a `UInt64`, as Go bytes, are `bytes64` of its bit-vector. -/
theorem word64Bytes_bv (w : UInt64) :
    (Sha256.word64Bytes w).map UInt8.toBitVec = crypto.sha1.bytes64 w.toBitVec := by
  simp [Sha256.word64Bytes, crypto.sha1.bytes64, List.range_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Nat.shiftRight_eq_div_pow]

/-- BtcLean's padding (shared with SHA-256), as Go bytes, is Perennial's `pad` of the
message's Go bytes. -/
theorem pad_bv (msg : List UInt8) :
    (Sha256.pad msg).map UInt8.toBitVec = crypto.sha1.pad (msg.map UInt8.toBitVec) := by
  simp only [Sha256.pad, crypto.sha1.pad, List.map_append, List.map_cons, List.map_replicate,
    word64Bytes_bv, List.length_map, List.append_assoc, List.cons_append]
  have h : (64 - (msg.length + 9) % 64) % 64 = (119 - msg.length % 64) % 64 := by omega
  rw [h]
  rfl

/-- Setting index `i` to `f b i` for each `i` of `[s, s + n)` in an array of size `N`
keeps the size, and every index below `s + n` holds `g`, provided `f` computes `g k` from
an array holding `g` below `k`. -/
theorem foldl_set_spec (f : Array UInt32 → Nat → UInt32) (g : Nat → BitVec 32) (N : Nat) :
    ∀ (n s : Nat) (a : Array UInt32), a.size = N → s + n ≤ N →
      (∀ t, t < s → (a[t]!).toBitVec = g t) →
      (∀ (b : Array UInt32) (k : Nat), b.size = N → s ≤ k → k < s + n →
        (∀ t, t < k → (b[t]!).toBitVec = g t) → (f b k).toBitVec = g k) →
      ((List.range' s n).foldl (fun b i => b.set! i (f b i)) a).size = N ∧
      ∀ t, t < s + n →
        (((List.range' s n).foldl (fun b i => b.set! i (f b i)) a)[t]!).toBitVec = g t := by
  intro n
  induction n with
  | zero => intro s a ha _ h _; simpa using ⟨ha, h⟩
  | succ n ih =>
    intro s a ha hn h hf
    simp only [List.range'_succ, List.foldl_cons]
    have hs : (a.set! s (f a s)).size = N := by simp [ha]
    have hset : ∀ t, t < s + 1 → ((a.set! s (f a s))[t]!).toBitVec = g t := by
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | h'
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact h t h'
      · subst h'; rw [Array.getElem!_set!_self _ _ _ (by omega)]
        exact hf a t ha (Nat.le_refl _) (by omega) h
    have := ih (s + 1) _ hs (by omega) hset (fun b k hb hk1 hk2 hk => hf b k hb (by omega)
        (by omega) hk)
    exact ⟨this.1, fun t ht => this.2 t (by omega)⟩

/-- `rotl x 1` is the bit-vector rotation by 1. -/
theorem rotl1_bv (x : UInt32) : (Sha1.rotl x 1).toBitVec = x.toBitVec.rotateLeft 1 := by
  simp [Sha1.rotl, BitVec.rotateLeft_def]
/-- `rotl x 5` is the bit-vector rotation by 5. -/
theorem rotl5_bv (x : UInt32) : (Sha1.rotl x 5).toBitVec = x.toBitVec.rotateLeft 5 := by
  simp [Sha1.rotl, BitVec.rotateLeft_def]
/-- `rotl x 30` is the bit-vector rotation by 30. -/
theorem rotl30_bv (x : UInt32) : (Sha1.rotl x 30).toBitVec = x.toBitVec.rotateLeft 30 := by
  simp [Sha1.rotl, BitVec.rotateLeft_def]

/-- BtcLean's SHA-1 message schedule of a 16-word block, as `compress` computes it. -/
def btcSchedule (block : Array UInt32) : Array UInt32 :=
  (List.range' 16 64).foldl
    (fun b a => b.set! a (Sha1.rotl (b[a - 3]! ^^^ b[a - 8]! ^^^ b[a - 14]! ^^^ b[a - 16]!) 1))
    ((List.range' 0 16).foldl (fun b a => b.set! a block[a]!) (Array.replicate 80 0))

/-- BtcLean's round function and constant of round `a`, as `compress` computes them. -/
def btcFk (a : Nat) (b c d : UInt32) : UInt32 × UInt32 :=
  if a < 20 then (b &&& c ||| ~~~b &&& d, 1518500249)
  else if a < 40 then (b ^^^ c ^^^ d, 1859775393)
  else if a < 60 then (b &&& c ||| b &&& d ||| c &&& d, 2400959708)
  else (b ^^^ c ^^^ d, 3395469782)

/-- One of BtcLean's 80 rounds, on the state tuple, over the schedule `W`. -/
def btcRound (W : Array UInt32) (s : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) (a : Nat) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  (Sha1.rotl s.1 5 + (btcFk a s.2.1 s.2.2.1 s.2.2.2.1).1 + s.2.2.2.2 +
    (btcFk a s.2.1 s.2.2.1 s.2.2.2.1).2 + W[a]!, s.1, Sha1.rotl s.2.1 30, s.2.2.1, s.2.2.2.1)

set_option maxRecDepth 20000 in
/-- BtcLean's `compress` is the fold of `btcRound` over the schedule `btcSchedule`, added
to the input state. -/
theorem compress_unfold (s block : Array UInt32) : Sha1.compress s block =
    let F := (List.range' 0 80).foldl (btcRound (btcSchedule block)) (s[0]!, s[1]!, s[2]!, s[3]!,
        s[4]!)
    #[s[0]! + F.1, s[1]! + F.2.1, s[2]! + F.2.2.1, s[3]! + F.2.2.2.1, s[4]! + F.2.2.2.2] := by
  simp only [Sha1.compress, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Id.run, pure_bind, btcSchedule, btcRound, btcFk,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv]
  rfl

/-- Reading a `UInt32` array past its end gives `0`. -/
theorem getElem!_out (a : Array UInt32) (t : Nat) (h : a.size ≤ t) : a[t]! = 0 := by
  rw [getElem!_neg a t (by omega)]; rfl

/-- Reading a `BitVec 32` array past its end gives `0`. -/
theorem getElem!_out' (a : Array (BitVec 32)) (t : Nat) (h : a.size ≤ t) : a[t]! = 0 := by
  rw [getElem!_neg a t (by omega)]; rfl

/-- With the block's words the big-endian words of `blk`, BtcLean's schedule is
Perennial's, at every index. -/
theorem schedule_bv (block : Array UInt32) (blk : List (BitVec 8))
    (hb : ∀ j, j < 16 → (block[j]!).toBitVec = crypto.sha1.be32At blk (4 * j)) (t : Nat) :
    ((btcSchedule block)[t]!).toBitVec = (crypto.sha1.schedule blk)[t]! := by
  have h1 := foldl_set_spec (fun _ a => block[a]!) (crypto.sha1.sched blk) 80 16 0
    (Array.replicate 80 0) (by simp) (by omega) (by intro t ht; omega)
    (by intro b k _ _ hk _; rw [hb k (by omega), crypto.sha1.sched_lt _ _ (by omega)])
  have h2 := foldl_set_spec
    (fun b a => Sha1.rotl (b[a - 3]! ^^^ b[a - 8]! ^^^ b[a - 14]! ^^^ b[a - 16]!) 1)
    (crypto.sha1.sched blk) 80 64 16 _ h1.1 (by omega) h1.2 (by
      intro b k _ hk1 _ hk
      rw [rotl1_bv, crypto.sha1.sched_ge _ _ hk1]
      simp only [UInt32.toBitVec_xor]
      rw [hk _ (by omega), hk _ (by omega), hk _ (by omega), hk _ (by omega)])
  have hs := crypto.sha1.schedule_spec blk
  by_cases ht : t < 80
  · rw [hs.2 t ht]; exact h2.2 t ht
  · rw [getElem!_out' _ _ (by omega)]
    unfold btcSchedule
    rw [getElem!_out _ _ (by rw [h2.1]; omega)]; rfl

/-- A BtcLean state's first five words, as Go words. -/
def stOf (s : Array UInt32) : crypto.sha1.St :=
  (s[0]!.toBitVec, s[1]!.toBitVec, s[2]!.toBitVec, s[3]!.toBitVec, s[4]!.toBitVec)

/-- A tuple of five words, as Go words. -/
def tupOf (x : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) : crypto.sha1.St :=
  (x.1.toBitVec, x.2.1.toBitVec, x.2.2.1.toBitVec, x.2.2.2.1.toBitVec, x.2.2.2.2.toBitVec)

/-- With the schedules equal, Perennial's round on the converted state is the conversion of
BtcLean's round. -/
theorem round_bv (W : Array UInt32) (blk : List (BitVec 8))
    (hW : ∀ t : Nat, (W[t]!).toBitVec = (crypto.sha1.schedule blk)[t]!)
    (x : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) (y : Nat) :
    crypto.sha1.round (crypto.sha1.schedule blk) (tupOf x) y = tupOf (btcRound W x y) := by
  obtain ⟨a, b, c, d, e⟩ := x
  simp only [crypto.sha1.round, btcRound, btcFk, tupOf]
  by_cases h1 : y < 20
  · simp [h1, rotl5_bv, rotl30_bv, UInt32.toBitVec_add, hW]
  by_cases h2 : y < 40
  · simp [h1, h2, rotl5_bv, rotl30_bv, UInt32.toBitVec_add, hW]
  by_cases h3 : y < 60
  · simp [h1, h2, h3, rotl5_bv, rotl30_bv, UInt32.toBitVec_add, hW]
  · simp [h1, h2, h3, rotl5_bv, rotl30_bv, UInt32.toBitVec_add, hW]

/-- With the block's words the big-endian words of `blk`, BtcLean's compression of a state
is Perennial's compression of the converted state. -/
theorem compress_bv (s block : Array UInt32) (blk : List (BitVec 8))
    (hb : ∀ j, j < 16 → (block[j]!).toBitVec = crypto.sha1.be32At blk (4 * j)) :
    stOf (Sha1.compress s block) = crypto.sha1.compress (stOf s) blk := by
  have hfold := List.foldl_hom tupOf (g₁ := btcRound (btcSchedule block))
    (g₂ := crypto.sha1.round (crypto.sha1.schedule blk)) (l := List.range' 0 80)
    (init := (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!))
    (fun x y => round_bv _ blk (schedule_bv block blk hb) x y)
  rw [compress_unfold]
  simp only [crypto.sha1.compress]
  rw [List.range_eq_range', show stOf s = tupOf (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!) from rfl, hfold]
  simp [stOf, tupOf, UInt32.toBitVec_add]

/-- Go's `uint32(b)` of a byte is `UInt8.toUInt32`. -/
theorem w32_of_u8 (b : UInt8) : W32 (uint.Z b.toBitVec) = b.toUInt32.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt
  simp [W32, uint.Z]

/-- BtcLean's big-endian word of four bytes is `be32At` of their Go bytes. -/
theorem beWord_bv (b0 b1 b2 b3 : UInt8) : (Sha256.beWord b0 b1 b2 b3).toBitVec =
    crypto.sha1.be32At [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec] 0 := by
  rw [← crypto.sha1.be32_go]
  simp only [w32_of_u8, Sha256.beWord, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
  rfl

/-- The big-endian bytes of a `UInt32`, as Go bytes, are `bytes32` of its bit-vector. -/
theorem wordBytes_bv (w : UInt32) :
    (Sha256.wordBytes w).map UInt8.toBitVec = crypto.sha1.bytes32 w.toBitVec := by
  simp [Sha256.wordBytes, crypto.sha1.bytes32]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.shiftRight_eq_div_pow]

/-- Pushing `f i` for each `i` of `l` appends the mapped list. -/
theorem foldl_push_eq {α : Type} (f : Nat → α) (a : Array α) (l : List Nat) :
    l.foldl (fun ws i => ws.push (f i)) a = a ++ (l.map f).toArray := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]

/-- `Sha256.toWords` is the map of `beWord` over the word indices. -/
theorem toWords_unfold (bytes : Array UInt8) : Sha256.toWords bytes =
    ((List.range' 0 (bytes.size / 4)).map fun i =>
      Sha256.beWord bytes[4 * i]! bytes[4 * i + 1]! bytes[4 * i + 2]! bytes[4 * i + 3]!).toArray :=
          by
  simp only [Sha256.toWords, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Id.run, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [foldl_push_eq]
  simp only [Array.mkEmpty_eq, Array.empty_append]
  rfl

/-- `be32At` past the end of the bytes is `0`. -/
theorem be32At_nil_drop (l : List (BitVec 8)) (i : Nat) (h : l.length ≤ i) :
    crypto.sha1.be32At l i = 0 := by
  simp [crypto.sha1.be32At, List.drop_eq_nil_of_le h]

/-- For bytes of a length divisible by 4, the `k`-th BtcLean word is `be32At` of the Go
bytes at `4 * k`, at every index. -/
theorem toWords_bv (bytes : Array UInt8) (h4 : bytes.size % 4 = 0) (k : Nat) :
    ((Sha256.toWords bytes)[k]!).toBitVec =
      crypto.sha1.be32At (bytes.toList.map UInt8.toBitVec) (4 * k) := by
  rw [toWords_unfold]
  by_cases hk : k < bytes.size / 4
  · rw [getElem!_pos _ k (by simp; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.zero_add,
      Nat.one_mul]
    rw [beWord_bv]
    symm
    have hb : ∀ i, i < bytes.size → (bytes.toList.map UInt8.toBitVec)[i]? = some
        (bytes[i]!).toBitVec := by
      intro i hi; simp [hi]
    exact crypto.sha1.be32At_eq _ _ _ _ _ _ (hb (4 * k) (by omega)) (hb (4 * k + 1) (by omega))
      (hb (4 * k + 2) (by omega)) (hb (4 * k + 3) (by omega))
  · rw [getElem!_neg _ k (by simp; omega), be32At_nil_drop _ _ (by simp; omega)]; rfl

/-- The `b`-th 16-word block of a word array, as `sha1State` builds it. -/
def blockOf (W : Array UInt32) (b : Nat) : Array UInt32 :=
  (List.range' 0 16).foldl (fun blk j => blk.set! j W[16 * b + j]!) (Array.replicate 16 0)

set_option maxRecDepth 20000 in
/-- `sha1State` is the fold of `compress` over the blocks of the padded words. -/
theorem sha1State_unfold (msg : List UInt8) : Sha1.sha1State msg =
    let W := Sha256.toWords (Sha256.pad msg).toArray
    (List.range' 0 (W.size / 16)).foldl (fun st b => Sha1.compress st (blockOf W b))
      Sha1.initialHash := by
  simp only [Sha1.sha1State, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Id.run, pure_bind, Nat.reduceSub, Nat.reduceAdd,
    Nat.reduceDiv, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- The `j`-th word of the `b`-th block is the `(16 * b + j)`-th word. -/
theorem blockOf_bv (W : Array UInt32) (b j : Nat) (hj : j < 16) :
    ((blockOf W b)[j]!).toBitVec = (W[16 * b + j]!).toBitVec :=
  (foldl_set_spec (fun _ j => W[16 * b + j]!) (fun j => (W[16 * b + j]!).toBitVec) 16 16 0
    (Array.replicate 16 0) (by simp) (by omega) (by intro t ht; omega)
    (by intro _ _ _ _ _ _; rfl)).2 j hj

/-- The `j`-th word of the `b`-th 64-byte block is the `(16 * b + j)`-th word. -/
theorem be32At_block (P : List (BitVec 8)) (b j : Nat) (hj : j < 16) :
    crypto.sha1.be32At ((P.drop (64 * b)).take 64) (4 * j) =
      crypto.sha1.be32At P (4 * (16 * b + j)) := by
  simp only [crypto.sha1.be32At, List.drop_take, List.take_take, List.drop_drop]
  congr 3
  · omega
  · congr 1; omega

/-- BtcLean's initial state is Perennial's. -/
theorem initialHash_bv : stOf Sha1.initialHash = crypto.sha1.init := rfl

/-- The digest bytes of a state, as Go bytes, are the `bytes32` of its five words. -/
theorem stateBytes_bv (s : Array UInt32) :
    (Sha1.stateBytes s).map UInt8.toBitVec =
      crypto.sha1.bytes32 (stOf s).1 ++ crypto.sha1.bytes32 (stOf s).2.1 ++
        crypto.sha1.bytes32 (stOf s).2.2.1 ++ crypto.sha1.bytes32 (stOf s).2.2.2.1 ++
        crypto.sha1.bytes32 (stOf s).2.2.2.2 := by
  simp only [Sha1.stateBytes, List.map_append, wordBytes_bv, stOf]

/-- **BtcLean's SHA-1 is Perennial's**: on every byte string, `BtcLean.Sha1.sha1`, as Go
bytes, is Perennial's pure `crypto.sha1.sha1` of the message's Go bytes. -/
theorem sha1_bv (msg : List UInt8) :
    (Sha1.sha1 msg).map UInt8.toBitVec = crypto.sha1.sha1 (msg.map UInt8.toBitVec) := by
  have hP := pad_bv msg
  have hlen : (Sha256.pad msg).length % 64 = 0 := by
    simp [Sha256.pad, Sha256.word64Bytes]; omega
  rw [Sha1.sha1, stateBytes_bv, sha1State_unfold]
  dsimp only
  generalize hW : Sha256.toWords (Sha256.pad msg).toArray = W
  have hWsize : W.size = (Sha256.pad msg).length / 4 := by
    rw [← hW, toWords_unfold]; simp
  have hwords : ∀ k, (W[k]!).toBitVec =
      crypto.sha1.be32At ((Sha256.pad msg).map UInt8.toBitVec) (4 * k) := by
    intro k
    rw [← hW, toWords_bv _ (by simp; omega)]
  have hfold := List.foldl_hom stOf
    (g₁ := fun st b => Sha1.compress st (blockOf W b))
    (g₂ := fun h i => crypto.sha1.compress h
      ((((Sha256.pad msg).map UInt8.toBitVec).drop (64 * i)).take 64))
    (l := List.range' 0 (W.size / 16)) (init := Sha1.initialHash) (by
      intro x y
      symm
      apply compress_bv
      intro j hj
      rw [blockOf_bv _ _ _ hj, hwords, be32At_block _ _ _ hj])
  simp only [crypto.sha1.sha1]
  rw [← hP, List.range_eq_range', ← initialHash_bv, List.length_map,
    show (Sha256.pad msg).length / 64 = W.size / 16 by rw [hWsize]; omega, hfold]

end Sha1Bridge
end TxscriptHash
end Perennial
