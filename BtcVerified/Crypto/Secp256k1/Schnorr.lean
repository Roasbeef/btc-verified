import BtcVerified.Crypto.Secp256k1.PubKey
import BtcVerified.Crypto.Secp256k1.TaggedHash
/-!
  # BIP340 Schnorr signature verification

  `Schnorr.verify pk m sig` transcribes the "Verification" algorithm of BIP340
  step for step:

  1. `P = lift_x(int(pk))`; fail if that fails.
  2. `r = int(sig[0:32])`; fail if `r ≥ p`.
  3. `s = int(sig[32:64])`; fail if `s ≥ n`.
  4. `e = int(hash_BIP0340/challenge(bytes(r) ‖ bytes(P) ‖ m)) mod n`.
  5. `R = s⋅G - e⋅P`.
  6. Fail if `R` is infinite, if `R` has odd `y`, or if `x(R) ≠ r`.
  7. Otherwise succeed.

  The public key must be exactly 32 bytes and the signature exactly 64; the
  message is an arbitrary byte string (BIP340 as revised in 2022; Taproot
  always passes a 32-byte sighash). `bytes(r)` is `sig[0:32]` itself, because
  `r < p < 2²⁵⁶` is then encoded by those very bytes; `bytes(P)` is recomputed
  from the lifted point.

  Batch verification and signing are out of scope.

  Checked claims:
  - `verify_eq_false_of_pubkey_length_ne`: a public key that is not 32 bytes
    is rejected.
  - `verify_eq_false_of_sig_length_ne`: a signature that is not 64 bytes is
    rejected.
-/

namespace BtcVerified.Secp256k1.Schnorr

open Point

/-- The BIP340 challenge `e = int(hash_BIP0340/challenge(rBytes ‖ bytes(P) ‖ m)) mod n`. -/
def challenge (rBytes : List UInt8) (P : Point) (msg : List UInt8) : Nat :=
  natOfBytes (taggedHash "BIP0340/challenge" (rBytes ++ serializeXOnly P ++ msg)) % groupOrder

/-- The final BIP340 check on `R = s⋅G - e⋅P`: it is not infinite, has even
`y`, and has `x(R) = r`. -/
def acceptsNonce (R : Point) (r : Nat) : Bool :=
  match R with
  | infinity => false
  | affine x y => y % 2 == 0 && x == r

/-- BIP340 Schnorr verification of `sig` on message `msg` under the x-only
public key `pubkey`. -/
def verify (pubkey msg sig : List UInt8) : Bool :=
  if pubkey.length = 32 ∧ sig.length = 64 then
    match liftX (natOfBytes pubkey) with
    | none => false
    | some P =>
      let r := natOfBytes (sig.take 32)
      let s := natOfBytes (sig.drop 32)
      if r < fieldPrime ∧ s < groupOrder then
        let e := challenge (sig.take 32) P msg
        let R := add (smul s generator) (smul e P).neg
        acceptsNonce R r
      else false
  else false

/-- A public key whose length is not 32 bytes fails verification, whatever the
message and signature. -/
theorem verify_eq_false_of_pubkey_length_ne {pubkey : List UInt8} (msg sig : List UInt8)
    (h : pubkey.length ≠ 32) : verify pubkey msg sig = false := by
  simp [verify, h]

/-- A signature whose length is not 64 bytes fails verification, whatever the
public key and message. -/
theorem verify_eq_false_of_sig_length_ne (pubkey msg : List UInt8) {sig : List UInt8}
    (h : sig.length ≠ 64) : verify pubkey msg sig = false := by
  simp [verify, h]

end BtcVerified.Secp256k1.Schnorr
