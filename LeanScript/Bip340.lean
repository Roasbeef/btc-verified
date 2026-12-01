import BtcLean.Crypto.Secp256k1
import BtcLean.Script.Taproot.Hash

/-!
  # A BIP340 signer for building test spends

  The repository's secp256k1 layer verifies Schnorr signatures but does not
  sign. This module transcribes BIP340's default signing algorithm (with
  auxiliary randomness supplied by the caller) over the same field, point and
  tagged-hash definitions, so worked examples can carry real signatures that
  the real `Schnorr.verify` checks at build time.

  `tweakSecretKey` is BIP341's `taproot_tweak_seckey`, the secret key of a
  Taproot output's key path, so key-path spends can be signed too.

  Nothing here is proved: the signer and the tweak are test and tooling
  code. The spend
  layer's guarantees never depend on it; they assume only that whatever
  signature is supplied verifies.
-/

namespace LeanScript.Bip340

open BtcLean.Secp256k1 Point

/-- Byte-wise exclusive or. -/
def xorBytes (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

/-- The point `sk⋅G`. -/
def publicPoint (sk : Nat) : Point := smul sk generator

/-- The 32-byte x-only public key of a secret key. -/
def publicKey (sk : Nat) : List UInt8 := serializeXOnly (publicPoint sk)

/-- Negate a scalar unless the point has even `y` (BIP340's key and nonce
normalisation). -/
def evenScalar (k : Nat) : Point → Nat
  | affine _ y => if y % 2 == 0 then k else groupOrder - k
  | infinity => k

/-- BIP340 signing of a 32-byte message with secret key `sk` and 32 bytes of
auxiliary randomness; `none` for an out-of-range key or a zero nonce. -/
def sign (sk : Nat) (msg aux : List UInt8) : Option (List UInt8) :=
  if sk = 0 ∨ groupOrder ≤ sk then none else
  let P := publicPoint sk
  let d := evenScalar sk P
  let t := xorBytes (bytesOfNat 32 d) (taggedHash "BIP0340/aux" aux)
  let k₀ := natOfBytes (taggedHash "BIP0340/nonce" (t ++ serializeXOnly P ++ msg)) % groupOrder
  if k₀ = 0 then none else
  let R := smul k₀ generator
  let k := evenScalar k₀ R
  let rBytes := serializeXOnly R
  let e := Schnorr.challenge rBytes P msg
  some (rBytes ++ bytesOfNat 32 ((k + e * d) % groupOrder))

/-- BIP341 `taproot_tweak_seckey`: the secret key of the output key that
the internal key `sk⋅G` tweaks to towards a merkle root (empty for none). -/
def tweakSecretKey (sk : Nat) (merkleRoot : List UInt8) : Nat :=
  let P := publicPoint sk
  let d := evenScalar sk P
  let t := natOfBytes (BtcLean.Script.Taproot.tapTweak (serializeXOnly P) merkleRoot)
  (d + t) % groupOrder

end LeanScript.Bip340
