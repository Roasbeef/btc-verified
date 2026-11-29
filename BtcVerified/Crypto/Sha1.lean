import BtcVerified.Crypto.Sha256
/-!
  # SHA-1

  A concrete, computable implementation of SHA-1 (FIPS 180-4) over byte
  strings, as needed by Bitcoin Script's `OP_SHA1`. SHA-1 is cryptographically
  broken; it is here only because consensus requires the opcode to compute it.

  The structure mirrors `Sha256`: big-endian word packing and the same
  padding (so the helpers `Sha256.pad`, `Sha256.toWords`, `Sha256.wordBytes`
  are reused), an 80-word message schedule with a one-bit rotation, and four
  20-round blocks of round function and constant. It is validated against the
  published vectors in `Tests`.

  Checked claims:
  - `sha1_length`: a SHA-1 digest is exactly 20 bytes.
-/

namespace BtcVerified.Sha1

/-- Rotate a 32-bit word left by `n` bits (`0 < n < 32`). -/
@[inline] def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- SHA-1 initial hash value `H[0..4]`. -/
def initialHash : Array UInt32 := #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]

/-- The SHA-1 compression function: fold a 16-word message block into the
current 5-word hash state. -/
def compress (state block : Array UInt32) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 80 0
  for i in [0:16] do
    w := w.set! i block[i]!
  for i in [16:80] do
    w := w.set! i (rotl (w[i - 3]! ^^^ w[i - 8]! ^^^ w[i - 14]! ^^^ w[i - 16]!) 1)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  for i in [0:80] do
    let (f, k) : UInt32 × UInt32 :=
      if i < 20 then ((b &&& c) ||| (~~~b &&& d), 0x5A827999)
      else if i < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
      else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
      else (b ^^^ c ^^^ d, 0xCA62C1D6)
    let t := rotl a 5 + f + e + k + w[i]!
    e := d; d := c; c := rotl b 30; b := a; a := t
  return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d, state[4]! + e]

/-- The final 5-word hash state of SHA-1: pad, split into 16-word blocks, and
fold each through the compression function. -/
def sha1State (msg : List UInt8) : Array UInt32 := Id.run do
  let words := Sha256.toWords (Sha256.pad msg).toArray
  let mut state := initialHash
  for b in [0:words.size / 16] do
    let mut block : Array UInt32 := Array.replicate 16 0
    for j in [0:16] do
      block := block.set! j words[16 * b + j]!
    state := compress state block
  return state

/-- The 20-byte digest of a 5-word hash state: each word unpacked big-endian,
in order. -/
def stateBytes (s : Array UInt32) : List UInt8 :=
  Sha256.wordBytes s[0]! ++ Sha256.wordBytes s[1]! ++ Sha256.wordBytes s[2]!
    ++ Sha256.wordBytes s[3]! ++ Sha256.wordBytes s[4]!

/-- SHA-1 of a byte string: the 20-byte digest. -/
def sha1 (msg : List UInt8) : List UInt8 := stateBytes (sha1State msg)

/-- A SHA-1 digest is exactly 20 bytes. -/
theorem sha1_length (msg : List UInt8) : (sha1 msg).length = 20 := by
  simp [sha1, stateBytes, Sha256.wordBytes]

end BtcVerified.Sha1
