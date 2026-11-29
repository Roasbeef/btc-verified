import BtcVerified.Crypto.Secp256k1.Field
import BtcVerified.Crypto.Secp256k1.Bytes
import BtcVerified.Crypto.Secp256k1.Point
import BtcVerified.Crypto.Secp256k1.PubKey
import BtcVerified.Crypto.Secp256k1.TaggedHash
import BtcVerified.Crypto.Secp256k1.Schnorr
import BtcVerified.Crypto.Secp256k1.Der
import BtcVerified.Crypto.Secp256k1.Ecdsa
/-!
  # secp256k1 and BIP340 (umbrella)

  The executable specification of the secp256k1 curve and of BIP340 Schnorr
  verification, one concern per module:

  - `Field` — the constants `p`, `n`, `b = 7` and `𝔽ₚ` arithmetic on `Nat`.
  - `Bytes` — BIP340 `int`/`bytes`: big-endian byte strings as numbers.
  - `Point` — affine points with infinity, the group law, scalar multiplication.
  - `PubKey` — `liftX`, x-only keys, SEC1 compressed/uncompressed/hybrid keys.
  - `TaggedHash` — BIP340 tagged hashes over the repository's SHA-256.
  - `Schnorr` — BIP340 verification.

  Checked claims: see each module's header.
-/
