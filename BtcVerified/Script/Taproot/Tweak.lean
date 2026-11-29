import BtcVerified.Crypto.Secp256k1.PubKey
import BtcVerified.Script.Taproot.Hash
/-!
  # The BIP341 key tweak

  A Taproot output key is the internal key tweaked towards the script tree
  (BIP341, `taproot_tweak_pubkey`):

  1. `P = lift_x(int(p))` for the 32-byte x-only internal key `p`; fail if it
     does not lift;
  2. `t = int(hash_TapTweak(p ‖ m))` for the merkle root `m` (empty for an
     output with no script tree); fail if `t ≥ n`;
  3. `Q = P + t⋅G`;
  4. the output key is `bytes(x(Q))`, with `y(Q) mod 2` as its parity.

  `Q` is never the point at infinity for a valid `t` unless `t` is the
  negated discrete logarithm of `P`; the function treats that case as a
  failure, since infinity has no x-only encoding.

  Checked claims:

  * `tweakPubKey_eq_none_of_length_ne`: an internal key that is not 32 bytes
    does not tweak.
  * `tweakPubKey_outputKey_length`: a tweaked output key is 32 bytes.
-/

namespace BtcVerified.Script.Taproot

open BtcVerified.Secp256k1 BtcVerified.Secp256k1.Point

/-- BIP341 `taproot_tweak_pubkey`: tweak the x-only internal key towards a
merkle root, returning whether the output point's `y` is odd and its 32-byte
x-only encoding; `none` if the key does not lift, the tweak is not below the
group order, or the result is the point at infinity. -/
def tweakPubKey (internalKey merkleRoot : List UInt8) : Option (Bool × List UInt8) :=
  match parseXOnly internalKey with
  | none => none
  | some P =>
    let t := natOfBytes (tapTweak internalKey merkleRoot)
    if t < groupOrder then
      match add P (smul t generator) with
      | infinity => none
      | affine x y => some (y % 2 == 1, bytesOfNat 32 x)
    else none

/-- An internal key whose length is not 32 bytes cannot be tweaked. -/
theorem tweakPubKey_eq_none_of_length_ne {internalKey : List UInt8} (merkleRoot : List UInt8)
    (h : internalKey.length ≠ 32) : tweakPubKey internalKey merkleRoot = none := by
  simp [tweakPubKey, parseXOnly_eq_none_of_length_ne h]

/-- A successfully tweaked output key is 32 bytes. -/
theorem tweakPubKey_outputKey_length {internalKey merkleRoot : List UInt8} {odd : Bool}
    {outputKey : List UInt8} (h : tweakPubKey internalKey merkleRoot = some (odd, outputKey)) :
    outputKey.length = 32 := by
  unfold tweakPubKey at h
  split at h
  · simp at h
  · dsimp only at h
    split_ifs at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, bytesOfNat_length]

end BtcVerified.Script.Taproot
