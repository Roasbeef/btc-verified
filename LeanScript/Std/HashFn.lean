import BtcLean.Crypto.Sha256
import BtcLean.Crypto.Hash160
import BtcLean.Crypto.Ripemd160

/-!
  # Hash functions of hash locks

  The four Script hash opcodes a hash lock may use, with the function each
  computes (the repository's own SHA-256, RIPEMD-160 and HASH160, the
  functions the interpreter calls), its opcode byte and its digest length.

  Checked claims:
  * `HashFn.apply_length`: each function's digest has its stated length.
-/

namespace LeanScript

open BtcLean

/-- A Script hash opcode usable in a hash lock. -/
inductive HashFn where
  /-- `OP_SHA256`. -/
  | sha256
  /-- `OP_HASH256`, double SHA-256. -/
  | hash256
  /-- `OP_RIPEMD160`. -/
  | ripemd160
  /-- `OP_HASH160`, RIPEMD-160 of SHA-256. -/
  | hash160
  deriving DecidableEq, Repr

namespace HashFn

/-- The function the opcode computes. -/
def apply : HashFn → List UInt8 → List UInt8
  | .sha256 => Sha256.sha256
  | .hash256 => Sha256.sha256d
  | .ripemd160 => Ripemd160.ripemd160
  | .hash160 => Hash160.hash160

/-- The opcode byte. -/
def opcode : HashFn → UInt8
  | .sha256 => 0xa8
  | .hash256 => 0xaa
  | .ripemd160 => 0xa6
  | .hash160 => 0xa9

/-- The digest length in bytes. -/
def digestLength : HashFn → Nat
  | .sha256 | .hash256 => 32
  | .ripemd160 | .hash160 => 20

/-- Each function's digest has its stated length. -/
theorem apply_length (fn : HashFn) (msg : List UInt8) :
    (fn.apply msg).length = fn.digestLength := by
  cases fn
  · exact Sha256.sha256_length _
  · exact Sha256.sha256_length _
  · exact Ripemd160.ripemd160_length _
  · exact Hash160.hash160_length _

end HashFn

end LeanScript
