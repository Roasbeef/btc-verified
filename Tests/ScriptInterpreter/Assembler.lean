import BtcVerified.Script.Num
import BtcVerified.Script.Interpreter.FindAndDelete

/-!
  # A test-side assembler for Bitcoin Core's script notation

  The notation of `script_tests.json`, as Bitcoin Core's `ParseScript` reads it
  (`src/core_read.cpp:61-104`, v28.0). Words are separated by spaces, tabs
  or newlines:

  * a decimal integer in `-0xFFFFFFFF..0xFFFFFFFF` is pushed as `CScript << n`
    does: `OP_1NEGATE`, `OP_0`, `OP_1..OP_16`, or the minimal Script number
    as a canonical push;
  * `0x…` inserts the raw hex bytes (not a push);
  * `'…'` pushes the quoted bytes canonically;
  * anything else is an opcode name, with or without its `OP_` prefix, from
    the names `GetOpName` gives `OP_RESERVED` and `OP_NOP..OP_NOP10`
    (`src/script/script.cpp:18-157`).

  Test infrastructure only; nothing here is trusted by the specification.
-/

namespace Tests.ScriptInterpreter

open BtcVerified.Script

/-- The opcode names `ParseScript` accepts (`OpCodeParser`, `core_read.cpp:28-47`). -/
def opcodeNames : List (String × UInt8) := [
  ("OP_RESERVED", 0x50), ("OP_NOP", 0x61), ("OP_VER", 0x62), ("OP_IF", 0x63),
  ("OP_NOTIF", 0x64), ("OP_VERIF", 0x65), ("OP_VERNOTIF", 0x66), ("OP_ELSE", 0x67),
  ("OP_ENDIF", 0x68), ("OP_VERIFY", 0x69), ("OP_RETURN", 0x6a),
  ("OP_TOALTSTACK", 0x6b), ("OP_FROMALTSTACK", 0x6c), ("OP_2DROP", 0x6d),
  ("OP_2DUP", 0x6e), ("OP_3DUP", 0x6f), ("OP_2OVER", 0x70), ("OP_2ROT", 0x71),
  ("OP_2SWAP", 0x72), ("OP_IFDUP", 0x73), ("OP_DEPTH", 0x74), ("OP_DROP", 0x75),
  ("OP_DUP", 0x76), ("OP_NIP", 0x77), ("OP_OVER", 0x78), ("OP_PICK", 0x79),
  ("OP_ROLL", 0x7a), ("OP_ROT", 0x7b), ("OP_SWAP", 0x7c), ("OP_TUCK", 0x7d),
  ("OP_CAT", 0x7e), ("OP_SUBSTR", 0x7f), ("OP_LEFT", 0x80), ("OP_RIGHT", 0x81),
  ("OP_SIZE", 0x82), ("OP_INVERT", 0x83), ("OP_AND", 0x84), ("OP_OR", 0x85),
  ("OP_XOR", 0x86), ("OP_EQUAL", 0x87), ("OP_EQUALVERIFY", 0x88),
  ("OP_RESERVED1", 0x89), ("OP_RESERVED2", 0x8a), ("OP_1ADD", 0x8b),
  ("OP_1SUB", 0x8c), ("OP_2MUL", 0x8d), ("OP_2DIV", 0x8e), ("OP_NEGATE", 0x8f),
  ("OP_ABS", 0x90), ("OP_NOT", 0x91), ("OP_0NOTEQUAL", 0x92), ("OP_ADD", 0x93),
  ("OP_SUB", 0x94), ("OP_MUL", 0x95), ("OP_DIV", 0x96), ("OP_MOD", 0x97),
  ("OP_LSHIFT", 0x98), ("OP_RSHIFT", 0x99), ("OP_BOOLAND", 0x9a),
  ("OP_BOOLOR", 0x9b), ("OP_NUMEQUAL", 0x9c), ("OP_NUMEQUALVERIFY", 0x9d),
  ("OP_NUMNOTEQUAL", 0x9e), ("OP_LESSTHAN", 0x9f), ("OP_GREATERTHAN", 0xa0),
  ("OP_LESSTHANOREQUAL", 0xa1), ("OP_GREATERTHANOREQUAL", 0xa2),
  ("OP_MIN", 0xa3), ("OP_MAX", 0xa4), ("OP_WITHIN", 0xa5),
  ("OP_RIPEMD160", 0xa6), ("OP_SHA1", 0xa7), ("OP_SHA256", 0xa8),
  ("OP_HASH160", 0xa9), ("OP_HASH256", 0xaa), ("OP_CODESEPARATOR", 0xab),
  ("OP_CHECKSIG", 0xac), ("OP_CHECKSIGVERIFY", 0xad), ("OP_CHECKMULTISIG", 0xae),
  ("OP_CHECKMULTISIGVERIFY", 0xaf), ("OP_NOP1", 0xb0),
  ("OP_CHECKLOCKTIMEVERIFY", 0xb1), ("OP_CHECKSEQUENCEVERIFY", 0xb2),
  ("OP_NOP4", 0xb3), ("OP_NOP5", 0xb4), ("OP_NOP6", 0xb5), ("OP_NOP7", 0xb6),
  ("OP_NOP8", 0xb7), ("OP_NOP9", 0xb8), ("OP_NOP10", 0xb9)]

/-- Look an opcode up by its name, with or without the `OP_` prefix. -/
def opcodeByName (word : String) : Option UInt8 :=
  (opcodeNames.find? fun (name, _) => name == word || name == "OP_" ++ word).map (·.2)

/-- `CScript << n` for a 64-bit integer (`script.h:428-440`). -/
def pushInteger (n : Int) : List UInt8 :=
  if n = -1 then [0x4f]
  else if n = 0 then [0x00]
  else if 1 ≤ n ∧ n ≤ 16 then [UInt8.ofNat (0x50 + n.toNat)]
  else pushEncoding (ScriptNum.encode n)

/-- The value of one hexadecimal digit. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Bytes from an even number of hexadecimal digits. -/
def parseHex : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest => do
    let h ← hexDigit hi
    let l ← hexDigit lo
    let tail ← parseHex rest
    pure (UInt8.ofNat (16 * h + l) :: tail)
  | [_] => none

/-- Assemble one word. -/
def assembleWord (word : String) : Option (List UInt8) :=
  let chars := word.toList
  let isDigits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit
  if isDigits chars || (chars.head? == some '-' && isDigits chars.tail) then
    let n : Int := if chars.head? == some '-' then -(String.ofList chars.tail).toNat!
      else word.toNat!
    if n.natAbs ≤ 0xffffffff then some (pushInteger n) else none
  else if chars.take 2 == ['0', 'x'] && 2 < chars.length then parseHex (chars.drop 2)
  else if 2 ≤ chars.length && chars.head? == some '\'' && chars.getLast? == some '\'' then
    some (pushEncoding ((String.ofList (chars.drop 1).dropLast).toUTF8.toList))
  else (opcodeByName word).map ([·])

/-- Assemble a script in Core's test notation, or `none` if it does not parse. -/
def assemble (source : String) : Option (List UInt8) := do
  let words := (source.split fun c => c == ' ' || c == '\t' || c == '\n').toList.map (·.toString)
  let parts ← (words.filter (· ≠ "")).mapM assembleWord
  pure parts.flatten

end Tests.ScriptInterpreter
