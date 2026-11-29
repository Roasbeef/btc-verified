import BtcVerified.Crypto.Sha256
/-!
  # BIP340 tagged hashes

  BIP340 domain-separates its hashes by a tag:
  `hash_tag(x) = SHA256(SHA256(tag) ‖ SHA256(tag) ‖ x)`, with the tag's UTF-8
  bytes. BIP340 itself uses the tags `BIP0340/challenge`, `BIP0340/aux` and
  `BIP0340/nonce`; BIP341/342 reuse the construction (`TapLeaf`, `TapBranch`,
  `TapTweak`, `TapSighash`), so this module depends on nothing but SHA-256.

  Checked claims:
  - `taggedHash_length`: a tagged hash is 32 bytes.
-/

namespace BtcVerified.Secp256k1

/-- The BIP340 tagged hash `SHA256(SHA256(tag) ‖ SHA256(tag) ‖ msg)` of a
message under the UTF-8 encoding of `tag`. -/
def taggedHash (tag : String) (msg : List UInt8) : List UInt8 :=
  let tagHash := Sha256.sha256 tag.toUTF8.toList
  Sha256.sha256 (tagHash ++ tagHash ++ msg)

/-- A tagged hash is exactly 32 bytes. -/
theorem taggedHash_length (tag : String) (msg : List UInt8) :
    (taggedHash tag msg).length = 32 :=
  Sha256.sha256_length _

end BtcVerified.Secp256k1
