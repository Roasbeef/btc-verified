import BtcVerified.Crypto.Secp256k1.Bytes
import BtcVerified.Crypto.Secp256k1.Point
/-!
  # secp256k1 public-key parsing

  Two public-key encodings reach Bitcoin consensus:

  - **x-only keys** (BIP340, used by Taproot): 32 bytes holding `x`; the key is
    the unique point with that `x` and an *even* `y` (`liftX`).
  - **SEC1 keys** (SEC 1 v2, §2.3.3–2.3.4, used by ECDSA): a tag byte, then
    big-endian coordinates.
    - `0x02`/`0x03` + `x` (33 bytes, *compressed*): the point with that `x`
      whose `y` is even (`02`) or odd (`03`).
    - `0x04` + `x` + `y` (65 bytes, *uncompressed*).
    - `0x06`/`0x07` + `x` + `y` (65 bytes, *hybrid*): uncompressed, and the
      tag must agree with the parity of `y` (`06` even, `07` odd).

    Every coordinate must be below `p` and the point must satisfy the curve
    equation. The total length must match the tag exactly; any other tag
    (including `0x00`, SEC1's encoding of the point at infinity) is rejected.
    These are the encodings Bitcoin Core passes to libsecp256k1's key parser,
    which accepts exactly this set; policy-level strictness (`SCRIPT_VERIFY_STRICTENC`
    rejecting hybrid keys) is a script-interpreter concern, not this module's.

  Decompression takes the square-root candidate `c^((p+1)/4)` and accepts it
  only if it squares back to `c = x³ + 7`. Soundness (`liftXWithParity_onCurve`)
  therefore needs nothing about `p`; *completeness* — that every `x` with a
  square root lifts, and so that compressed encodings round-trip — rests on
  `p` being prime and is an open obligation.

  Checked claims:
  - `liftXWithParity_onCurve`, `liftX_onCurve`: a lifted point is on the curve.
  - `liftX_hasEvenY`: a point produced by `liftX` has even `y`.
  - `liftX_eq_none_of_le`: `x ≥ p` never lifts.
  - `parseSec1_onCurve`: every successfully parsed SEC1 key is an affine point
    on the curve.
  - `parseSec1_serializeUncompressed`: parsing the uncompressed encoding of an
    affine point on the curve returns that point.
  - `parseXOnly_eq_none_of_length_ne`: an x-only key that is not 32 bytes is
    rejected.
-/

namespace BtcVerified.Secp256k1

open Point

/-- Lift `x` to the curve point with that `x` and with `y` odd if `wantOdd`,
even otherwise (SEC1 decompression). Fails if `x ≥ p` or `x³ + 7` is not a
square. If the square root is `0` the parity request cannot be met and
`(x, 0)` is returned, as libsecp256k1 does; secp256k1 has no such point. -/
def liftXWithParity (x : Nat) (wantOdd : Bool) : Option Point :=
  if x < fieldPrime then
    let c := (x * x * x + curveB) % fieldPrime
    let y := Field.sqrtCandidate c
    if y * y % fieldPrime = c then
      some (affine x (if (y % 2 == 1) == wantOdd then y else Field.neg y))
    else none
  else none

/-- BIP340 `lift_x`: the curve point with the given `x` and even `y`, if any. -/
def liftX (x : Nat) : Option Point := liftXWithParity x false

/-- Parse a BIP340 x-only public key: exactly 32 bytes, lifted with `liftX`. -/
def parseXOnly (bytes : List UInt8) : Option Point :=
  if bytes.length = 32 then liftX (natOfBytes bytes) else none

/-- Parse a SEC1-encoded public key in any form Bitcoin consensus accepts:
compressed (`02`/`03`), uncompressed (`04`) or hybrid (`06`/`07`). -/
def parseSec1 : List UInt8 → Option Point
  | [] => none
  | tag :: rest =>
    if rest.length = 32 ∧ (tag = 0x02 ∨ tag = 0x03) then
      liftXWithParity (natOfBytes rest) (tag == 0x03)
    else if rest.length = 64 ∧ (tag = 0x04 ∨ tag = 0x06 ∨ tag = 0x07) then
      let x := natOfBytes (rest.take 32)
      let y := natOfBytes (rest.drop 32)
      if (affine x y).OnCurve ∧ (tag = 0x04 ∨ (y % 2 == 1) = (tag == 0x07)) then
        some (affine x y)
      else none
    else none

/-- The 33-byte SEC1 compressed encoding (`02`/`03` by parity of `y`, then
`x`); the point at infinity encodes as `[0x00]`. -/
def serializeCompressed : Point → List UInt8
  | infinity => [0x00]
  | affine x y => (if y % 2 = 0 then 0x02 else 0x03) :: bytesOfNat 32 x

/-- The 65-byte SEC1 uncompressed encoding (`04`, `x`, `y`); the point at
infinity encodes as `[0x00]`. -/
def serializeUncompressed : Point → List UInt8
  | infinity => [0x00]
  | affine x y => 0x04 :: (bytesOfNat 32 x ++ bytesOfNat 32 y)

/-- The BIP340 32-byte x-only encoding `bytes(x)` of a point; the point at
infinity has none and encodes as 32 zero bytes. -/
def serializeXOnly : Point → List UInt8
  | infinity => bytesOfNat 32 0
  | affine x _ => bytesOfNat 32 x

/-- If `y * y ≡ c (mod p)` then also `(-y) * (-y) ≡ c (mod p)`, for `y ≤ p`. -/
private theorem neg_sq_mod {y c : Nat} (hy : y ≤ fieldPrime)
    (h : y * y % fieldPrime = c % fieldPrime) :
    Field.neg y * Field.neg y % fieldPrime = c % fieldPrime := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Field.natCast_neg hy, neg_mul_neg,
    ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  exact h

/-- Every point lifted from an `x`, with either parity request, is on the
curve. -/
theorem liftXWithParity_onCurve {x : Nat} {wantOdd : Bool} {P : Point}
    (h : liftXWithParity x wantOdd = some P) : P.OnCurve := by
  unfold liftXWithParity at h
  dsimp only at h
  have hlt := Field.sqrtCandidate_lt ((x * x * x + curveB) % fieldPrime)
  generalize Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) = y at *
  by_cases hx : x < fieldPrime
  · by_cases hsq : y * y % fieldPrime = (x * x * x + curveB) % fieldPrime
    · rw [ite_eq_left hx, ite_eq_left hsq, Option.some.injEq] at h
      subst h
      have hsq' : y * y % fieldPrime = (x * x * x + curveB) % fieldPrime % fieldPrime := by
        rw [Nat.mod_mod]; exact hsq
      refine ⟨hx, ?_, ?_⟩
      · split
        · exact hlt
        · exact Field.neg_lt _
      · rw [← Nat.mod_mod (x * x * x + curveB)]
        split
        · exact hsq'
        · exact neg_sq_mod hlt.le hsq'
    · simp [hx, hsq] at h
  · simp [hx] at h

/-- Every point produced by `liftX` is on the curve. -/
theorem liftX_onCurve {x : Nat} {P : Point} (h : liftX x = some P) : P.OnCurve :=
  liftXWithParity_onCurve h

/-- Every point produced by `liftX` has even `y`. -/
theorem liftX_hasEvenY {x : Nat} {P : Point} (h : liftX x = some P) : P.HasEvenY := by
  unfold liftX liftXWithParity at h
  dsimp only at h
  have hlt := Field.sqrtCandidate_lt ((x * x * x + curveB) % fieldPrime)
  generalize Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) = y at *
  by_cases hx : x < fieldPrime
  · by_cases hsq : y * y % fieldPrime = (x * x * x + curveB) % fieldPrime
    · rw [ite_eq_left hx, ite_eq_left hsq, Option.some.injEq] at h
      subst h
      have hodd := fieldPrime_odd
      simp only [HasEvenY]
      by_cases hy : y % 2 = 1
      · rw [ite_eq_right (by simp [hy]), Field.neg,
          Nat.mod_eq_of_lt (by omega : fieldPrime - y < fieldPrime)]
        omega
      · rw [ite_eq_left (by simp [hy])]
        omega
    · simp [hx, hsq] at h
  · simp [hx] at h

/-- An `x` at or above the field prime never lifts. -/
theorem liftX_eq_none_of_le {x : Nat} (hx : fieldPrime ≤ x) : liftX x = none := by
  simp [liftX, liftXWithParity, Nat.not_lt.mpr hx]

/-- An x-only key whose length is not 32 bytes is rejected. -/
theorem parseXOnly_eq_none_of_length_ne {bytes : List UInt8} (h : bytes.length ≠ 32) :
    parseXOnly bytes = none := by
  simp [parseXOnly, h]

/-- Every successfully parsed SEC1 key is an affine point on the curve. -/
theorem parseSec1_onCurve {bytes : List UInt8} {P : Point} (h : parseSec1 bytes = some P) :
    P.OnCurve := by
  match bytes with
  | [] => simp [parseSec1] at h
  | tag :: rest =>
    simp only [parseSec1] at h
    split_ifs at h with h₁ h₂ h₃
    · exact liftXWithParity_onCurve h
    · cases h; exact h₃.1

/-- Parsing the uncompressed SEC1 encoding of an affine point on the curve
returns that point. -/
theorem parseSec1_serializeUncompressed {x y : Nat} (h : (affine x y).OnCurve) :
    parseSec1 (serializeUncompressed (affine x y)) = some (affine x y) := by
  have hx : x < 256 ^ 32 := lt_trans h.1 (by decide)
  have hy : y < 256 ^ 32 := lt_trans h.2.1 (by decide)
  simp [parseSec1, serializeUncompressed, List.take_left', List.drop_left',
    natOfBytes_bytesOfNat hx, natOfBytes_bytesOfNat hy, h]

end BtcVerified.Secp256k1
