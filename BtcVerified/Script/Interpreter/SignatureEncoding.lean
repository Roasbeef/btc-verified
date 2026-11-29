/-!
  # Strict DER signature encoding (BIP66)

  Under `SCRIPT_VERIFY_DERSIG` a non-empty ECDSA signature must be a strict
  DER `SEQUENCE { INTEGER r, INTEGER s }` followed by one hash-type byte, or
  the script fails. This is Bitcoin Core's `IsValidSignatureEncoding`
  (`src/script/interpreter.cpp:97-170`, v28.0), restated byte by byte. It is
  the only signature-encoding rule that is consensus: the hash-type, low-S
  and public-key-type checks are policy (`interpreter.cpp:200-226`).

  Checked claims:
  * `isValidSignatureEncoding_length`: an accepted signature is 9 to 73 bytes
    long.
-/

namespace BtcVerified.Script

/-- BIP66 strict DER: `0x30 len 0x02 lenR R 0x02 lenS S hashtype`, where the
total length matches, both integers are non-empty, non-negative (high bit of
the first byte clear) and carry no unnecessary leading zero byte. -/
def isValidSignatureEncoding (sig : List UInt8) : Bool :=
  -- Every index below is in range once the length checks before it pass.
  let at_ (i : Nat) : Nat := ((sig[i]?).getD 0).toNat
  let size := sig.length
  let lenR := at_ 3
  let lenS := at_ (5 + lenR)
  if size < 9 ∨ 73 < size then false else
    at_ 0 == 0x30 && at_ 1 == size - 3 &&
    5 + lenR < size && lenR + lenS + 7 == size &&
    -- R: an INTEGER, non-empty, non-negative, minimally padded.
    at_ 2 == 0x02 && lenR != 0 && at_ 4 < 0x80 &&
    !(1 < lenR && at_ 4 == 0 && at_ 5 < 0x80) &&
    -- S: likewise.
    at_ (lenR + 4) == 0x02 && lenS != 0 && at_ (lenR + 6) < 0x80 &&
    !(1 < lenS && at_ (lenR + 6) == 0 && at_ (lenR + 7) < 0x80)

/-- A signature accepted by the strict DER test is between 9 and 73 bytes
long. -/
theorem isValidSignatureEncoding_length {sig : List UInt8}
    (h : isValidSignatureEncoding sig = true) : 9 ≤ sig.length ∧ sig.length ≤ 73 := by
  refine Classical.byContradiction fun hlen => ?_
  have : sig.length < 9 ∨ 73 < sig.length := by omega
  simp [isValidSignatureEncoding, this] at h

end BtcVerified.Script
