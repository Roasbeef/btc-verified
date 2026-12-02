import BtcLean.Crypto.Secp256k1.PubKey
import BtcLean.Crypto.Secp256k1.Der
/-!
  # ECDSA verification over secp256k1, as Bitcoin consensus runs it

  `Ecdsa.verify P z r s` is textbook ECDSA verification (SEC 1 v2, §4.1.4):

  1. Reject unless `1 ≤ r ≤ n - 1` and `1 ≤ s ≤ n - 1`.
  2. `e = z mod n` (the message hash read as a 256-bit big-endian integer,
     reduced modulo `n`; for secp256k1 the hash and `n` are both 256 bits,
     so no truncation happens).
  3. `w = s⁻¹ mod n`, `u₁ = e·w mod n`, `u₂ = r·w mod n`.
  4. `R = u₁·G + u₂·P`; reject if `R = O`.
  5. Accept iff `x(R) mod n = r`.

  The scalar inverse is Fermat's `s^(n-2) mod n` with the existing `powMod`;
  it is the inverse because `n` is prime (`Secp256k1.Primality`), as
  `Ecdsa.mul_scalarInv` in `Secp256k1.Order` states.

  `Ecdsa.verifyEncoded` is the consensus entry point, following Core's
  `CPubKey::Verify` (`src/pubkey.cpp` at `v28.0`, lines 279–294) with the
  BIP66 gate of `script/interpreter.cpp` in front:

  1. parse the public key as SEC1 (`parseSec1`: compressed, uncompressed or
     hybrid); fail if it does not parse;
  2. if `strictDer`, reject unless `Der.isStrict` (BIP66);
  3. parse the signature with `Der.parseLax`; fail if it does not parse;
  4. **normalise `s` to low-S** (`normalizeS`, Core's call to
     `secp256k1_ecdsa_signature_normalize`, line 292): libsecp256k1's
     verifier rejects `s > n/2`, so Core first replaces such an `s` by
     `n - s`. Consensus therefore accepts both `s` and `n - s`; low-S is only
     a policy rule (`SCRIPT_VERIFY_LOW_S`), not modelled here;
  5. `verify`, with `z` the big-endian value of the 32-byte `msgHash`.

  The signature bytes are the DER encoding **without** the trailing
  sighash-type byte, and `msgHash` must be exactly 32 bytes (Core passes a
  `uint256`).

  Checked claims:
  - `verify_eq_false_of_r_eq_zero`, `verify_eq_false_of_s_eq_zero`,
    `verify_eq_false_of_le_r`, `verify_eq_false_of_le_s`: `r = 0`, `s = 0`,
    `r ≥ n`, `s ≥ n` are rejected.
  - `normalizeS_le`, `normalizeS_sub`: low-S normalisation lands in
    `[0, n/2]` and identifies `s` with `n - s`.
  - `verifyLowS_sub`: verification after normalisation is invariant under
    `s ↦ n - s`.
  - `verifyEncoded_eq_verifyLowS`: `verifyEncoded` factors through the key
    parser, the optional BIP66 gate, the lax parser and `verifyLowS`.
  - `verifyEncoded_eq_of_parseLax_sub`: two encodings with the same BIP66
    verdict whose lax parses are `(r, s)` and `(r, n - s)` get the same
    verdict.
  - `verifyEncoded_eq_false_of_msgHash_length_ne`: a message hash that is not
    32 bytes is rejected.
  - `verifyEncoded_eq_false_of_not_isStrict`: under `strictDer`, a
    non-BIP66 encoding is rejected.
-/

namespace BtcLean.Secp256k1.Ecdsa

open Point

/-- Scalar inverse modulo the group order by Fermat: `a^(n-2) mod n`. It
sends `0` to `0`; for `a` not divisible by `n` it is the inverse because `n`
is prime. -/
def scalarInv (a : Nat) : Nat := powMod a (groupOrder - 2) groupOrder

/-- Textbook ECDSA verification of `(r, s)` on the message-hash integer `z`
under the public point `pubkey`: `r, s ∈ [1, n-1]`, and with `w = s⁻¹`,
`R = (z·w mod n)·G + (r·w mod n)·P` is finite with `x(R) mod n = r`. -/
def verify (pubkey : Point) (z r s : Nat) : Bool :=
  if 0 < r ∧ r < groupOrder ∧ 0 < s ∧ s < groupOrder then
    let w := scalarInv s
    let u₁ := z % groupOrder * w % groupOrder
    let u₂ := r * w % groupOrder
    match add (smul u₁ generator) (smul u₂ pubkey) with
    | infinity => false
    | affine x _ => x % groupOrder == r
  else false

/-- Low-S normalisation (`secp256k1_ecdsa_signature_normalize`): an `s`
above `n/2` becomes `n - s`; any other `s` is unchanged. -/
def normalizeS (s : Nat) : Nat := if groupOrder / 2 < s then groupOrder - s else s

/-- Verification as Core performs it on a parsed signature: normalise `s` to
low-S, then `verify`. -/
def verifyLowS (pubkey : Point) (z r s : Nat) : Bool := verify pubkey z r (normalizeS s)

/-- Consensus ECDSA check of a signature (DER bytes **without** the
sighash-type byte) on the 32-byte `msgHash` under a SEC1 public key, as
Core's `CPubKey::Verify`, preceded by the BIP66 strict-DER gate when
`strictDer` is set. -/
def verifyEncoded (strictDer : Bool) (pubkey sig msgHash : List UInt8) : Bool :=
  if msgHash.length = 32 then
    match parseSec1 pubkey with
    | none => false
    | some P =>
      if strictDer && !Der.isStrict sig then false
      else
        match Der.parseLax sig with
        | none => false
        | some (r, s) => verifyLowS P (natOfBytes msgHash) r s
  else false

/-- Verification rejects `r = 0`. -/
theorem verify_eq_false_of_r_eq_zero (pubkey : Point) (z s : Nat) :
    verify pubkey z 0 s = false := by
  simp [verify]

/-- Verification rejects `s = 0`. -/
theorem verify_eq_false_of_s_eq_zero (pubkey : Point) (z r : Nat) :
    verify pubkey z r 0 = false := by
  simp [verify]

/-- Verification rejects every `r ≥ n`. -/
theorem verify_eq_false_of_le_r (pubkey : Point) (z : Nat) {r : Nat} (s : Nat)
    (hr : groupOrder ≤ r) : verify pubkey z r s = false := by
  simp [verify, Nat.not_lt.mpr hr]

/-- Verification rejects every `s ≥ n`. -/
theorem verify_eq_false_of_le_s (pubkey : Point) (z r : Nat) {s : Nat}
    (hs : groupOrder ≤ s) : verify pubkey z r s = false := by
  simp [verify, Nat.not_lt.mpr hs]

/-- Low-S normalisation of any `s ≤ n` gives at most `n/2`. -/
theorem normalizeS_le {s : Nat} (hs : s ≤ groupOrder) : normalizeS s ≤ groupOrder / 2 := by
  have hodd : groupOrder % 2 = 1 := by decide
  unfold normalizeS
  split_ifs with h <;> omega

/-- For `s ≤ n`, `s` and `n - s` normalise to the same low-S value. -/
theorem normalizeS_sub {s : Nat} (hs : s ≤ groupOrder) :
    normalizeS (groupOrder - s) = normalizeS s := by
  have hodd : groupOrder % 2 = 1 := by decide
  unfold normalizeS
  split_ifs <;> omega

/-- For `s ≤ n`, verification after low-S normalisation gives the same verdict
for `s` and for `n - s`. -/
theorem verifyLowS_sub (pubkey : Point) (z r : Nat) {s : Nat} (hs : s ≤ groupOrder) :
    verifyLowS pubkey z r (groupOrder - s) = verifyLowS pubkey z r s := by
  simp only [verifyLowS, normalizeS_sub hs]

/-- `verifyEncoded` is: a 32-byte message hash, a SEC1 key that parses, the
BIP66 gate if `strictDer`, a lax parse `(r, s)`, and `verifyLowS` on the
hash's big-endian value. -/
theorem verifyEncoded_eq_verifyLowS (strictDer : Bool) (pubkey sig msgHash : List UInt8) :
    verifyEncoded strictDer pubkey sig msgHash =
      (msgHash.length == 32 &&
        match parseSec1 pubkey, Der.parseLax sig with
        | some P, some (r, s) =>
          (!strictDer || Der.isStrict sig) && verifyLowS P (natOfBytes msgHash) r s
        | _, _ => false) := by
  unfold verifyEncoded
  by_cases hm : msgHash.length = 32
  · simp only [hm, ite_true, beq_self_eq_true, Bool.true_and]
    cases parseSec1 pubkey with
    | none => rfl
    | some P =>
      cases strictDer <;> cases Der.isStrict sig <;> cases Der.parseLax sig <;> rfl
  · simp [hm]

/-- Two signature encodings with the same BIP66 verdict, whose lax parses are
`(r, s)` and `(r, n - s)`, get the same consensus verdict on every key and
message hash. -/
theorem verifyEncoded_eq_of_parseLax_sub (strictDer : Bool) (pubkey msgHash : List UInt8)
    {sig sig' : List UInt8} {r s : Nat} (hstrict : Der.isStrict sig' = Der.isStrict sig)
    (hsig : Der.parseLax sig = some (r, s)) (hsig' : Der.parseLax sig' = some (r, groupOrder - s)) :
    verifyEncoded strictDer pubkey sig' msgHash = verifyEncoded strictDer pubkey sig msgHash := by
  have hs : s ≤ groupOrder := (Der.parseLax_lt hsig).2.le
  rw [verifyEncoded_eq_verifyLowS, verifyEncoded_eq_verifyLowS, hsig, hsig', hstrict]
  cases parseSec1 pubkey with
  | none => rfl
  | some P => simp only [verifyLowS_sub P _ r hs]

/-- A message hash that is not 32 bytes fails verification. -/
theorem verifyEncoded_eq_false_of_msgHash_length_ne (strictDer : Bool) (pubkey sig : List UInt8)
    {msgHash : List UInt8} (h : msgHash.length ≠ 32) :
    verifyEncoded strictDer pubkey sig msgHash = false := by
  simp [verifyEncoded, h]

/-- With `strictDer` set, a signature that is not BIP66 strict DER fails
verification. -/
theorem verifyEncoded_eq_false_of_not_isStrict (pubkey msgHash : List UInt8) {sig : List UInt8}
    (h : Der.isStrict sig = false) : verifyEncoded true pubkey sig msgHash = false := by
  rw [verifyEncoded_eq_verifyLowS, h]
  cases parseSec1 pubkey <;> cases Der.parseLax sig <;> simp

end BtcLean.Secp256k1.Ecdsa
