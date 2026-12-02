import BtcLean.Crypto.Sha256
import Txscript.Crypto.Hash.Sha1Equiv
import Txscript.Crypto.Hash.Sha256Pure

/-!
  # BtcLean's SHA-256 is SHA-256 in the shape of Go's code

  Two pure definitions of FIPS 180-4 SHA-256: `BtcLean.Sha256.sha256`
  (`BtcLean/Crypto/Sha256.lean`, over `UInt8`/`UInt32`, with imperative
  loops) and `TxscriptHash.S256.sha256` (`Sha256Pure.lean`, over Go's
  `w8`/`w32` bit-vectors, in the shape of Go's `blockGeneric`, the function
  the proofs of Go's `crypto/sha256` are stated against). `sha256_bv`
  proves them equal on every byte string, with no evaluation on concrete
  data, on the pattern of `Sha1Bridge.sha1_bv`: the paddings, the word
  packing and the digest bytes are the lemmas `Sha1Bridge` proves for the
  helpers SHA-1 shares with SHA-256 (`pad_bv`, `toWords_bv`, `blockOf_bv`,
  `be32At_block`, `wordBytes_bv`); the schedules agree at every index
  (`schedule_bv`, by `Sha1Bridge.foldl_set_spec` against the recursive
  `S256.sched`); each round agrees (`round_bv`), hence the compression
  (`compress_bv`, by `List.foldl_hom`); the round constants agree
  (`roundConstants_bv`) and so do the initial states (`initialHash_bv`).

  Checked claims:
  * `rotr_bv`: BtcLean's right rotation by `n` is the left rotation by
    `32 - n`, for the ten amounts SHA-256 uses.
  * `roundConstants_bv`, `initialHash_bv`.
  * `schedule_bv`, `round_bv`, `compress_bv`, `sha256State_unfold`.
  * `sha256_bv`: `(BtcLean.Sha256.sha256 msg).map UInt8.toBitVec =
    S256.sha256 (msg.map UInt8.toBitVec)`.
-/

namespace Perennial
namespace TxscriptHash
namespace Sha256Bridge

open _root_.BtcLean
open Sha1Bridge (foldl_set_spec getElem!_out getElem!_out' pad_bv toWords_bv toWords_unfold
  blockOf blockOf_bv be32At_block wordBytes_bv)

/-- BtcLean's right rotation by `n`, for `0 < n < 32`, is the left rotation by `32 - n`. -/
theorem rotr_bv (x : UInt32) (n : Nat) (h1 : 0 < n) (h2 : n < 32) :
    (Sha256.rotr x (UInt32.ofNat n)).toBitVec = x.toBitVec.rotateLeft (32 - n) := by
  have hn : (UInt32.ofNat n).toNat = n := by simp; omega
  rw [Sha256.rotr, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
    BitVec.rotateLeft_def, BitVec.or_comm]
  have h32 : (32 - UInt32.ofNat n).toBitVec.toNat % 32 = 32 - n := by
    rw [UInt32.toNat_toBitVec, UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, hn]; simp; omega), hn]
    simp; omega
  have hn' : (UInt32.ofNat n).toBitVec.toNat % 32 = n := by
    rw [UInt32.toNat_toBitVec, hn]; omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, BitVec.toNat_umod]
  simp only [show (32 : BitVec 32).toNat = 32 from rfl, h32, hn',
    show (32 - n) % 32 = 32 - n by omega, show 32 - (32 - n) = n by omega]

/-- The ten rotations. -/
theorem rotr7 (x : UInt32) : (Sha256.rotr x 7).toBitVec = x.toBitVec.rotateLeft 25 :=
  rotr_bv x 7 (by omega) (by omega)
theorem rotr18 (x : UInt32) : (Sha256.rotr x 18).toBitVec = x.toBitVec.rotateLeft 14 :=
  rotr_bv x 18 (by omega) (by omega)
theorem rotr17 (x : UInt32) : (Sha256.rotr x 17).toBitVec = x.toBitVec.rotateLeft 15 :=
  rotr_bv x 17 (by omega) (by omega)
theorem rotr19 (x : UInt32) : (Sha256.rotr x 19).toBitVec = x.toBitVec.rotateLeft 13 :=
  rotr_bv x 19 (by omega) (by omega)
theorem rotr6 (x : UInt32) : (Sha256.rotr x 6).toBitVec = x.toBitVec.rotateLeft 26 :=
  rotr_bv x 6 (by omega) (by omega)
theorem rotr11 (x : UInt32) : (Sha256.rotr x 11).toBitVec = x.toBitVec.rotateLeft 21 :=
  rotr_bv x 11 (by omega) (by omega)
theorem rotr25 (x : UInt32) : (Sha256.rotr x 25).toBitVec = x.toBitVec.rotateLeft 7 :=
  rotr_bv x 25 (by omega) (by omega)
theorem rotr2 (x : UInt32) : (Sha256.rotr x 2).toBitVec = x.toBitVec.rotateLeft 30 :=
  rotr_bv x 2 (by omega) (by omega)
theorem rotr13 (x : UInt32) : (Sha256.rotr x 13).toBitVec = x.toBitVec.rotateLeft 19 :=
  rotr_bv x 13 (by omega) (by omega)
theorem rotr22 (x : UInt32) : (Sha256.rotr x 22).toBitVec = x.toBitVec.rotateLeft 10 :=
  rotr_bv x 22 (by omega) (by omega)

/-- `x >>> n` of a `UInt32`, as a bit-vector. -/
theorem shr_bv (x : UInt32) (n : Nat) (h : n < 32) :
    (x >>> UInt32.ofNat n).toBitVec = x.toBitVec >>> n := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  congr 1
  simp; omega

/-- BtcLean's round constants are Go's `_K`. -/
theorem roundConstants_bv : Sha256.roundConstants.toList.map UInt32.toBitVec = S256.goK := by
  decide

/-- Reading a round constant. -/
theorem roundConstant_bv (i : Nat) : (Sha256.roundConstants[i]!).toBitVec = S256.goK[i]! := by
  rw [← roundConstants_bv]
  by_cases hi : i < Sha256.roundConstants.size
  · rw [getElem!_pos Sha256.roundConstants i hi,
      getElem!_pos _ i (by simp only [List.length_map, Array.length_toList]; exact hi)]
    simp
  · rw [getElem!_out _ _ (by omega), getElem!_neg _ i (by simp; omega)]; rfl

/-- BtcLean's SHA-256 message schedule of a 16-word block, as `compress` computes it. -/
def btcSchedule (block : Array UInt32) : Array UInt32 :=
  (List.range' 16 48).foldl
    (fun b i => b.set! i (b[i - 16]! +
      (Sha256.rotr b[i - 15]! 7 ^^^ Sha256.rotr b[i - 15]! 18 ^^^ b[i - 15]! >>> 3) + b[i - 7]! +
      (Sha256.rotr b[i - 2]! 17 ^^^ Sha256.rotr b[i - 2]! 19 ^^^ b[i - 2]! >>> 10)))
    ((List.range' 0 16).foldl (fun b i => b.set! i block[i]!) (Array.replicate 64 0))

/-- The eight working variables of BtcLean's loop. -/
abbrev Tup := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

/-- One of BtcLean's 64 rounds, on the working variables, over the schedule `W`, written
with the projections `compress`'s loop uses. -/
def btcRound (W : Array UInt32) (b : Tup) (a : Nat) : Tup :=
  (b.2.2.2.2.2.2.2 + (Sha256.rotr b.2.2.2.2.1 6 ^^^ Sha256.rotr b.2.2.2.2.1 11 ^^^
      Sha256.rotr b.2.2.2.2.1 25) +
    (b.2.2.2.2.1 &&& b.2.2.2.2.2.1 ^^^ ~~~b.2.2.2.2.1 &&& b.2.2.2.2.2.2.1) +
    Sha256.roundConstants[a]! + W[a]! +
    ((Sha256.rotr b.1 2 ^^^ Sha256.rotr b.1 13 ^^^ Sha256.rotr b.1 22) +
      (b.1 &&& b.2.1 ^^^ b.1 &&& b.2.2.1 ^^^ b.2.1 &&& b.2.2.1)),
   b.1, b.2.1, b.2.2.1,
   b.2.2.2.1 + (b.2.2.2.2.2.2.2 + (Sha256.rotr b.2.2.2.2.1 6 ^^^ Sha256.rotr b.2.2.2.2.1 11 ^^^
      Sha256.rotr b.2.2.2.2.1 25) +
    (b.2.2.2.2.1 &&& b.2.2.2.2.2.1 ^^^ ~~~b.2.2.2.2.1 &&& b.2.2.2.2.2.2.1) +
    Sha256.roundConstants[a]! + W[a]!),
   b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1)

/-- BtcLean's `compress` is a fold over the 64 rounds of some step function that agrees with
`btcRound` at every argument. -/
theorem compress_shape (s block : Array UInt32) : ∃ F : Tup → Nat → Tup,
    (∀ x y, F x y = btcRound (btcSchedule block) x y) ∧
    Sha256.compress s block =
      #[s[0]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).1,
        s[1]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.1,
        s[2]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.2.1,
        s[3]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.2.2.1,
        s[4]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.2.2.2.1,
        s[5]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.2.2.2.2.1,
        s[6]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.2.2.2.2.2.1,
        s[7]! + ((List.range' 0 64).foldl F (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
          s[7]!)).2.2.2.2.2.2.2] := by
  refine ⟨?F, ?h1, ?h2⟩
  case h2 =>
    simp only [Sha256.compress, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.forIn_pure_yield_eq_foldl, Id.run, pure_bind, Nat.reduceSub, Nat.reduceAdd,
      Nat.reduceDiv]
    rfl
  case h1 =>
    intro x y
    rfl

/-- BtcLean's `compress` is the fold of `btcRound` over the schedule `btcSchedule`, added
to the input state. -/
theorem compress_unfold (s block : Array UInt32) : Sha256.compress s block =
    let F := (List.range' 0 64).foldl (btcRound (btcSchedule block))
      (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!, s[7]!)
    #[s[0]! + F.1, s[1]! + F.2.1, s[2]! + F.2.2.1, s[3]! + F.2.2.2.1, s[4]! + F.2.2.2.2.1,
      s[5]! + F.2.2.2.2.2.1, s[6]! + F.2.2.2.2.2.2.1, s[7]! + F.2.2.2.2.2.2.2] := by
  obtain ⟨F, hF, hc⟩ := compress_shape s block
  rw [hc, show F = btcRound (btcSchedule block) from funext fun x => funext fun y => hF x y]

/-- With the block's words the big-endian words of `blk`, BtcLean's schedule is Go's, at
every index below 64. -/
theorem schedule_bv (block : Array UInt32) (blk : List (BitVec 8))
    (hb : ∀ j, j < 16 → (block[j]!).toBitVec = crypto.sha1.be32At blk (4 * j)) (t : Nat)
    (ht : t < 64) :
    ((btcSchedule block)[t]!).toBitVec = S256.sched blk t := by
  have h1 := foldl_set_spec (fun _ a => block[a]!) (S256.sched blk) 64 16 0
    (Array.replicate 64 0) (by simp) (by omega) (by intro t ht; omega)
    (by intro b k _ _ hk _; rw [hb k (by omega), S256.sched_lt _ _ (by omega)])
  have h2 := foldl_set_spec
    (fun b i => b[i - 16]! +
      (Sha256.rotr b[i - 15]! 7 ^^^ Sha256.rotr b[i - 15]! 18 ^^^ b[i - 15]! >>> 3) + b[i - 7]! +
      (Sha256.rotr b[i - 2]! 17 ^^^ Sha256.rotr b[i - 2]! 19 ^^^ b[i - 2]! >>> 10))
    (S256.sched blk) 64 48 16 _ h1.1 (by omega) h1.2 (by
      intro b k _ hk1 _ hk
      rw [S256.sched_ge _ _ hk1]
      simp only [UInt32.toBitVec_add, UInt32.toBitVec_xor, rotr7, rotr18, rotr17, rotr19,
        show (3 : UInt32) = UInt32.ofNat 3 from rfl, show (10 : UInt32) = UInt32.ofNat 10 from rfl,
        shr_bv _ 3 (by omega), shr_bv _ 10 (by omega)]
      rw [hk _ (by omega), hk _ (by omega), hk _ (by omega), hk _ (by omega)]
      simp only [S256.sig0, S256.sig1]
      ac_rfl)
  exact h2.2 t ht

/-- A tuple of eight words, as Go words. -/
def tupOf (x : Tup) : S256.St :=
  ⟨x.1.toBitVec, x.2.1.toBitVec, x.2.2.1.toBitVec, x.2.2.2.1.toBitVec, x.2.2.2.2.1.toBitVec,
    x.2.2.2.2.2.1.toBitVec, x.2.2.2.2.2.2.1.toBitVec, x.2.2.2.2.2.2.2.toBitVec⟩

/-- A BtcLean state's eight words, as Go words. -/
def stOf (s : Array UInt32) : S256.St :=
  tupOf (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!, s[7]!)

/-- With the schedules equal below 64, Go's round on the converted state is the conversion
of BtcLean's round, for the 64 rounds. -/
theorem round_bv (W : Array UInt32) (blk : List (BitVec 8))
    (hW : ∀ t : Nat, t < 64 → (W[t]!).toBitVec = S256.sched blk t)
    (x : Tup) (y : Nat) (hy : y < 64) :
    S256.round blk (tupOf x) y = tupOf (btcRound W x y) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := x
  simp only [S256.round, btcRound, tupOf, S256.bsig0, S256.bsig1, S256.ch, S256.maj,
    UInt32.toBitVec_add, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    rotr6, rotr11, rotr25, rotr2, rotr13, rotr22, roundConstant_bv, hW y hy]

/-- With the block's words the big-endian words of `blk`, BtcLean's compression of a state
is Go's compression of the converted state. -/
theorem compress_bv (s block : Array UInt32) (blk : List (BitVec 8))
    (hb : ∀ j, j < 16 → (block[j]!).toBitVec = crypto.sha1.be32At blk (4 * j)) :
    stOf (Sha256.compress s block) = S256.compress (stOf s) blk := by
  have hfold : ∀ (l : List Nat) (x : Tup), (∀ y ∈ l, y < 64) →
      l.foldl (S256.round blk) (tupOf x) = tupOf (l.foldl (btcRound (btcSchedule block)) x) := by
    intro l
    induction l with
    | nil => intro x _; rfl
    | cons y l ih =>
      intro x hl
      simp only [List.foldl_cons]
      rw [round_bv _ blk (fun t ht => schedule_bv block blk hb t ht) x y
        (hl y List.mem_cons_self)]
      exact ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz))
  rw [compress_unfold]
  simp only [S256.compress]
  rw [List.range_eq_range', show stOf s = tupOf (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!,
    s[7]!) from rfl, hfold _ _ (by intro y hy; simp [List.mem_range'] at hy; omega)]
  simp [stOf, tupOf, UInt32.toBitVec_add]

/-- BtcLean's initial state is Go's. -/
theorem initialHash_bv : stOf Sha256.initialHash = S256.init := rfl

set_option maxRecDepth 20000 in
/-- `sha256State` is the fold of `compress` over the blocks of the padded words. -/
theorem sha256State_unfold (msg : List UInt8) : Sha256.sha256State msg =
    let W := Sha256.toWords (Sha256.pad msg).toArray
    (List.range' 0 (W.size / 16)).foldl (fun st b => Sha256.compress st (blockOf W b))
      Sha256.initialHash := by
  simp only [Sha256.sha256State, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Id.run, pure_bind, Nat.reduceSub, Nat.reduceAdd,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- The digest bytes of a state, as Go bytes, are Go's digest bytes of its eight words. -/
theorem stateBytes_bv (s : Array UInt32) :
    (Sha256.stateBytes s).map UInt8.toBitVec = S256.digestBytes (stOf s) := by
  simp only [Sha256.stateBytes, List.map_append, wordBytes_bv, stOf, tupOf, S256.digestBytes]

/-- **BtcLean's SHA-256 is Go's**: on every byte string, `BtcLean.Sha256.sha256`, as Go
bytes, is `S256.sha256` of the message's Go bytes. -/
theorem sha256_bv (msg : List UInt8) :
    (Sha256.sha256 msg).map UInt8.toBitVec = S256.sha256 (msg.map UInt8.toBitVec) := by
  have hP := pad_bv msg
  rw [Sha256.sha256, stateBytes_bv, sha256State_unfold]
  dsimp only
  generalize hW : Sha256.toWords (Sha256.pad msg).toArray = W
  have hWsize : W.size = (Sha256.pad msg).length / 4 := by
    rw [← hW, toWords_unfold]; simp
  have hwords : ∀ k, (W[k]!).toBitVec =
      crypto.sha1.be32At ((Sha256.pad msg).map UInt8.toBitVec) (4 * k) := by
    intro k
    rw [← hW, toWords_bv _ (by simp [Sha256.pad, Sha256.word64Bytes]; omega)]
  have hfold := List.foldl_hom stOf
    (g₁ := fun st b => Sha256.compress st (blockOf W b))
    (g₂ := fun h i => S256.compress h
      ((((Sha256.pad msg).map UInt8.toBitVec).drop (64 * i)).take 64))
    (l := List.range' 0 (W.size / 16)) (init := Sha256.initialHash) (by
      intro x y
      symm
      apply compress_bv
      intro j hj
      rw [blockOf_bv _ _ _ hj, hwords, be32At_block _ _ _ hj])
  simp only [S256.sha256, S256.compressAll]
  rw [← hP, List.range_eq_range', ← initialHash_bv, List.length_map,
    show (Sha256.pad msg).length / 64 = W.size / 16 by rw [hWsize]; omega, hfold]

end Sha256Bridge
end TxscriptHash
end Perennial
