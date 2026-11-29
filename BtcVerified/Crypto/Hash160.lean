import BtcVerified.Crypto.Ripemd160
/-!
  # HASH160

  Bitcoin's `HASH160 = RIPEMD160 ∘ SHA256`: the 20-byte hash inside
  pay-to-pubkey-hash and pay-to-script-hash outputs and the `OP_HASH160`
  opcode. Both halves are the computable implementations in `Sha256` and
  `Ripemd160`.

  Checked claims:
  - `hash160_length`: a HASH160 digest is exactly 20 bytes.
-/

namespace BtcVerified.Hash160

/-- Bitcoin's HASH160: `RIPEMD160(SHA256(msg))`. -/
def hash160 (msg : List UInt8) : List UInt8 := Ripemd160.ripemd160 (Sha256.sha256 msg)

/-- A HASH160 digest is exactly 20 bytes. -/
theorem hash160_length (msg : List UInt8) : (hash160 msg).length = 20 :=
  Ripemd160.ripemd160_length _

end BtcVerified.Hash160
