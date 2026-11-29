import BtcVerified.Crypto.Hash160
import BtcVerified.Crypto.Sha1
import Tests.GoldenVectors
/-!
  # Script hash vectors

  Published test vectors for the hashes Bitcoin Script needs beyond SHA-256:
  RIPEMD-160 (vectors from the RIPEMD-160 specification), SHA-1 (FIPS 180-4
  examples), and HASH160. Each `#guard` runs at build time.

  Provenance: the empty/"a"/"abc"/"message digest"/alphabet, 56-character and
  62-character RIPEMD-160 vectors and the SHA-1 empty/"abc"/448-bit vectors are
  the standards' published values, and every expected digest below was also
  cross-checked against Python's `hashlib` (`hashlib.new('ripemd160')`, `sha1`).
  The 64-byte and 100-byte (block-boundary) vectors, and the HASH160 of 64
  `a` bytes, exist only in that cross-check. The generator-pubkey HASH160 is
  the well-known `751e76e8…` and was also cross-checked.
-/

namespace Tests.ScriptHashes

open BtcVerified Tests.GoldenVectors

set_option linter.hashCommand false

/-- The ASCII bytes of a string. -/
def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-! ## RIPEMD-160 -/

#guard some (Ripemd160.ripemd160 []) == hexBytes? "9c1185a5c5e9fc54612808977ee8f548b2258d31"
#guard some (Ripemd160.ripemd160 (ascii "a")) ==
  hexBytes? "0bdc9d2d256b3ee9daae347be6f4dc835a467ffe"
#guard some (Ripemd160.ripemd160 (ascii "abc")) ==
  hexBytes? "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
#guard some (Ripemd160.ripemd160 (ascii "message digest")) ==
  hexBytes? "5d0689ef49d2fae572b881b123a85ffa21595f36"
#guard some (Ripemd160.ripemd160 (ascii "abcdefghijklmnopqrstuvwxyz")) ==
  hexBytes? "f71c27109c692c1b56bbdceb5b9d2865b3708dbc"
-- The 56-character vector from the specification.
#guard some (Ripemd160.ripemd160
    (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
  hexBytes? "12a053384a9c0c88e405a06c27dcf49ada62eb2b"
-- The 62-character vector from the specification.
#guard some (Ripemd160.ripemd160
    (ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789")) ==
  hexBytes? "b0e20b6e3116640286ed3a87a5713079b21f5189"
-- Block boundary: exactly 64 bytes, and 100 bytes (two blocks).
#guard some (Ripemd160.ripemd160 (List.replicate 64 0x61)) ==
  hexBytes? "9dfb7d374ad924f3f88de96291c33e9abed53e32"
#guard some (Ripemd160.ripemd160 (List.replicate 100 0x61)) ==
  hexBytes? "fdcd0faf7faa5b59f4b5757dc8bc901091880461"

/-! ## SHA-1 -/

#guard some (Sha1.sha1 []) == hexBytes? "da39a3ee5e6b4b0d3255bfef95601890afd80709"
#guard some (Sha1.sha1 (ascii "abc")) == hexBytes? "a9993e364706816aba3e25717850c26c9cd0d89d"
-- The 448-bit FIPS 180-4 vector.
#guard some (Sha1.sha1
    (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
  hexBytes? "84983e441c3bd26ebaae4aa1f95129e5e54670f1"
-- Block boundary: exactly 64 bytes, and 100 bytes (two blocks).
#guard some (Sha1.sha1 (List.replicate 64 0x61)) ==
  hexBytes? "0098ba824b5c16427bd7a1122a5a442a25ec644d"
#guard some (Sha1.sha1 (List.replicate 100 0x61)) ==
  hexBytes? "7f9000257a4918d7072655ea468540cdcbd42e0c"

/-! ## HASH160 -/

-- The compressed secp256k1 generator public key.
#guard (hexBytes? "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
    |>.map Hash160.hash160) ==
  hexBytes? "751e76e8199196d454941c45d1b3a323f1433bd6"
-- A 64-byte input (block boundary for the SHA-256 half).
#guard some (Hash160.hash160 (List.replicate 64 0x61)) ==
  hexBytes? "57591c6b8f00df7d36a642cc94021dda9ccd43fc"

end Tests.ScriptHashes
