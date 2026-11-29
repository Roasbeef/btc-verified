import BtcVerified.Script.Num
/-!
  # Script number vectors

  The proofs in `BtcVerified.Script.Num` show that decoding and encoding
  agree with each other. These vectors pin both to the byte strings
  Bitcoin Core's `CScriptNum` produces and accepts. They cover the sign
  boundaries, the extra sign byte, the 4-byte operand limit, 5-byte values,
  non-minimal padding and negative zero.

  Each `#guard` runs at build time.
-/

namespace Tests.ScriptNum

open BtcVerified.Script

set_option linter.hashCommand false

/-- A minimal vector: the integer encodes to exactly these bytes, the bytes
decode to the integer, and they pass the minimal-encoding test. -/
def minimalVector (n : Int) (bytes : List UInt8) : Bool :=
  ScriptNum.encode n == bytes && ScriptNum.decode bytes == n &&
    ScriptNum.IsMinimal bytes

#guard minimalVector 0 []
#guard minimalVector 1 [0x01]
#guard minimalVector (-1) [0x81]
#guard minimalVector 127 [0x7f]
#guard minimalVector (-127) [0xff]
#guard minimalVector 128 [0x80, 0x00]
#guard minimalVector (-128) [0x80, 0x80]
#guard minimalVector 255 [0xff, 0x00]
#guard minimalVector (-255) [0xff, 0x80]
#guard minimalVector 256 [0x00, 0x01]
#guard minimalVector 32767 [0xff, 0x7f]
#guard minimalVector (-32768) [0x00, 0x80, 0x80]
#guard minimalVector (2 ^ 31 - 1) [0xff, 0xff, 0xff, 0x7f]
#guard minimalVector (-(2 ^ 31 - 1)) [0xff, 0xff, 0xff, 0xff]

-- Five-byte values: results of 4-byte arithmetic, and the
-- `OP_CHECKLOCKTIMEVERIFY`/`OP_CHECKSEQUENCEVERIFY` operand width.
#guard minimalVector (2 ^ 31) [0x00, 0x00, 0x00, 0x80, 0x00]
#guard minimalVector (-(2 ^ 31)) [0x00, 0x00, 0x00, 0x80, 0x80]
#guard minimalVector (2 ^ 32 - 2) [0xfe, 0xff, 0xff, 0xff, 0x00]
#guard minimalVector (2 ^ 39 - 1) [0xff, 0xff, 0xff, 0xff, 0x7f]

/-! ## Non-minimal encodings -/

-- `01 00` pads the value 1 with a zero byte.
#guard ScriptNum.decode [0x01, 0x00] == 1
#guard !ScriptNum.IsMinimal [0x01, 0x00]
#guard ScriptNum.read true 4 [0x01, 0x00] == none
#guard ScriptNum.read false 4 [0x01, 0x00] == some 1

-- `01 80` carries the sign of -1 in a byte it does not need; `81 80` is
-- the minimal -129, since `0x81` already uses its high bit.
#guard ScriptNum.decode [0x01, 0x80] == -1
#guard !ScriptNum.IsMinimal [0x01, 0x80]
#guard minimalVector (-129) [0x81, 0x80]

-- Negative zero `80` and the padded zeros decode to 0, are not minimal, and
-- are false as Booleans.
#guard ScriptNum.decode [0x80] == 0
#guard !ScriptNum.IsMinimal [0x80]
#guard !castToBool [0x80]
#guard ScriptNum.decode [0x00] == 0
#guard !ScriptNum.IsMinimal [0x00]
#guard ScriptNum.decode [0x00, 0x00, 0x80] == 0
#guard !ScriptNum.IsMinimal [0x00, 0x00, 0x80]
#guard !castToBool [0x00, 0x00, 0x80]

/-! ## Operand length limit -/

#guard ScriptNum.read true 4 [0xff, 0xff, 0xff, 0x7f] == some (2 ^ 31 - 1)
#guard ScriptNum.read true 4 [0x00, 0x00, 0x00, 0x80, 0x00] == none
#guard ScriptNum.read true 5 [0x00, 0x00, 0x00, 0x80, 0x00] == some (2 ^ 31)
#guard ScriptNum.read false 0 [] == some 0
#guard ScriptNum.read false 0 [0x01] == none

end Tests.ScriptNum
