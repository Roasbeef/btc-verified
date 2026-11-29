import BtcVerified.Crypto.Sha256
/-!
  # RIPEMD-160

  A concrete, computable implementation of RIPEMD-160 (Dobbertin, Bosselaers,
  Preneel, 1996) over byte strings. It is the outer half of Bitcoin's
  `HASH160 = RIPEMD160 ∘ SHA256`, the hash behind pay-to-pubkey-hash and
  pay-to-script-hash addresses and the `OP_RIPEMD160` / `OP_HASH160` opcodes.

  Unlike SHA-256, RIPEMD-160 packs words little-endian, appends the message
  length little-endian, and runs two parallel lines of 80 steps (different
  message-word orders, rotation amounts, round functions and constants) whose
  results are combined into the chaining state. Like `Sha256`, these are
  ordinary computable `def`s, so a digest evaluates by reduction and is
  validated against the published vectors in `Tests`.

  Checked claims:
  - `ripemd160_length`: a RIPEMD-160 digest is exactly 20 bytes.
-/

namespace BtcVerified.Ripemd160

/-- Rotate a 32-bit word left by `n` bits (`0 < n < 32`). -/
@[inline] def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- Pack four bytes into a little-endian 32-bit word. -/
@[inline] def leWord (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Unpack a 32-bit word into its four little-endian bytes. -/
@[inline] def leWordBytes (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

/-- Pad a message to a multiple of 64 bytes: append `0x80`, then zero bytes, then
the 64-bit little-endian bit length. -/
def pad (msg : List UInt8) : List UInt8 :=
  let len := msg.length
  let zeros := (64 - (len + 9) % 64) % 64
  msg ++ 0x80 :: List.replicate zeros 0x00 ++ (Sha256.word64Bytes (UInt64.ofNat (len * 8))).reverse

/-- The initial chaining value `h0..h4`. -/
def initialHash : Array UInt32 := #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]

/-- Message-word selection order `r(j)` of the left line, steps `0..79`. -/
def leftOrder : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

/-- Message-word selection order `r'(j)` of the right line, steps `0..79`. -/
def rightOrder : Array Nat := #[
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

/-- Rotation amounts `s(j)` of the left line, steps `0..79`. -/
def leftShift : Array UInt32 := #[
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

/-- Rotation amounts `s'(j)` of the right line, steps `0..79`. -/
def rightShift : Array UInt32 := #[
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

/-- The additive constant of the left line in step `j`. -/
def leftConstant (j : Nat) : UInt32 :=
  if j < 16 then 0x00000000
  else if j < 32 then 0x5A827999
  else if j < 48 then 0x6ED9EBA1
  else if j < 64 then 0x8F1BBCDC
  else 0xA953FD4E

/-- The additive constant of the right line in step `j`. -/
def rightConstant (j : Nat) : UInt32 :=
  if j < 16 then 0x50A28BE6
  else if j < 32 then 0x5C4DD124
  else if j < 48 then 0x6D703EF3
  else if j < 64 then 0x7A6D76E9
  else 0x00000000

/-- The nonlinear round function of step `j` (`f₀ … f₄`, by blocks of 16 steps). -/
def roundFunction (j : Nat) (x y z : UInt32) : UInt32 :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| (~~~x &&& z)
  else if j < 48 then (x ||| ~~~y) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& ~~~z)
  else x ^^^ (y ||| ~~~z)

/-- The RIPEMD-160 compression function: run both 80-step lines over a 16-word
(little-endian) block and combine them into the chaining state. -/
def compress (state block : Array UInt32) : Array UInt32 := Id.run do
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut a' := a
  let mut b' := b
  let mut c' := c
  let mut d' := d
  let mut e' := e
  for j in [0:80] do
    let t := rotl (a + roundFunction j b c d + block[leftOrder[j]!]! + leftConstant j)
      leftShift[j]! + e
    a := e; e := d; d := rotl c 10; c := b; b := t
    let t' := rotl (a' + roundFunction (79 - j) b' c' d' + block[rightOrder[j]!]! +
      rightConstant j) rightShift[j]! + e'
    a' := e'; e' := d'; d' := rotl c' 10; c' := b'; b' := t'
  return #[state[1]! + c + d', state[2]! + d + e', state[3]! + e + a',
           state[4]! + a + b', state[0]! + b + c']

/-- The little-endian 32-bit words of a byte array (length assumed a multiple of 4). -/
def toWords (bytes : Array UInt8) : Array UInt32 := Id.run do
  let mut ws : Array UInt32 := Array.mkEmpty (bytes.size / 4)
  for i in [0:bytes.size / 4] do
    ws := ws.push (leWord bytes[4 * i]! bytes[4 * i + 1]! bytes[4 * i + 2]! bytes[4 * i + 3]!)
  return ws

/-- The final 5-word chaining state of RIPEMD-160: pad, split into 16-word
blocks, and fold each through the compression function. -/
def ripemd160State (msg : List UInt8) : Array UInt32 := Id.run do
  let words := toWords (pad msg).toArray
  let mut state := initialHash
  for b in [0:words.size / 16] do
    let mut block : Array UInt32 := Array.replicate 16 0
    for j in [0:16] do
      block := block.set! j words[16 * b + j]!
    state := compress state block
  return state

/-- The 20-byte digest of a 5-word chaining state: each word unpacked
little-endian, in order. -/
def stateBytes (s : Array UInt32) : List UInt8 :=
  leWordBytes s[0]! ++ leWordBytes s[1]! ++ leWordBytes s[2]! ++ leWordBytes s[3]!
    ++ leWordBytes s[4]!

/-- RIPEMD-160 of a byte string: the 20-byte digest. -/
def ripemd160 (msg : List UInt8) : List UInt8 := stateBytes (ripemd160State msg)

/-- A RIPEMD-160 digest is exactly 20 bytes. -/
theorem ripemd160_length (msg : List UInt8) : (ripemd160 msg).length = 20 := by
  simp [ripemd160, stateBytes, leWordBytes]

end BtcVerified.Ripemd160
