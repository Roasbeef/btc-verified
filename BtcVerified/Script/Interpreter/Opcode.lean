/-!
  # Opcode meanings

  Every opcode byte has one meaning for the interpreter. This module gives the
  meanings names, one constructor per behaviour, and maps each byte to its
  meaning following Bitcoin Core's `opcodetype` table (`src/script/script.h`,
  v28.0, lines 65-212) and the `EvalScript` switch
  (`src/script/interpreter.cpp:483-1218`). Bytes that share a behaviour share
  a constructor: the direct and PUSHDATA pushes, the small-integer pushes, the
  upgradable NOPs, the fifteen disabled opcodes, and every byte that reaches
  the `default: BAD_OPCODE` arm.

  Checked claims:
  * `ofByte_isConditional`: exactly the bytes `0x63..0x68` are conditional
    opcodes, the range Core evaluates even in an unexecuted branch.
  * `ofByte_isDisabled`: exactly the fifteen bytes Core lists at
    `interpreter.cpp:456-471` are disabled.
  * `ofByte_eq_pushNumber`: the small-integer pushes push values from `-1`
    to `16`.
-/

namespace BtcVerified.Script

/-- What an opcode byte means to the interpreter. -/
inductive Opcode where
  /-- `OP_0`, the direct pushes `0x01..0x4b` and `OP_PUSHDATA1/2/4`: push the
  token's payload. -/
  | pushData
  /-- `OP_1NEGATE` and `OP_1..OP_16`: push the given small integer. -/
  | pushNumber (value : Int)
  /-- Bytes that fail when executed: `OP_RESERVED`, `OP_VER`, `OP_RESERVED1`,
  `OP_RESERVED2` and every byte from `0xbb` (`OP_SUCCESS187` in tapscript,
  where the spend-mode pre-scan handles it) to `0xff`. -/
  | invalid
  /-- `OP_NOP`. -/
  | nop
  /-- `OP_NOP1` and `OP_NOP4..OP_NOP10`: no effect under consensus
  (`SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS` is policy). -/
  | upgradableNop
  /-- `OP_CHECKLOCKTIMEVERIFY` (formerly `OP_NOP2`). -/
  | checkLockTimeVerify
  /-- `OP_CHECKSEQUENCEVERIFY` (formerly `OP_NOP3`). -/
  | checkSequenceVerify
  /-- `OP_IF` (`negated = false`) and `OP_NOTIF` (`negated = true`). -/
  | opIf (negated : Bool)
  /-- `OP_VERIF` and `OP_VERNOTIF`: fail wherever they are reached, because
  they lie in the conditional byte range. -/
  | verIf
  /-- `OP_ELSE`. -/
  | opElse
  /-- `OP_ENDIF`. -/
  | endIf
  /-- `OP_VERIFY`. -/
  | verify
  /-- `OP_RETURN`. -/
  | opReturn
  /-- `OP_TOALTSTACK`. -/
  | toAltStack
  /-- `OP_FROMALTSTACK`. -/
  | fromAltStack
  /-- `OP_2DROP`. -/
  | twoDrop
  /-- `OP_2DUP`. -/
  | twoDup
  /-- `OP_3DUP`. -/
  | threeDup
  /-- `OP_2OVER`. -/
  | twoOver
  /-- `OP_2ROT`. -/
  | twoRot
  /-- `OP_2SWAP`. -/
  | twoSwap
  /-- `OP_IFDUP`. -/
  | ifDup
  /-- `OP_DEPTH`. -/
  | depth
  /-- `OP_DROP`. -/
  | drop
  /-- `OP_DUP`. -/
  | dup
  /-- `OP_NIP`. -/
  | nip
  /-- `OP_OVER`. -/
  | over
  /-- `OP_PICK`. -/
  | pick
  /-- `OP_ROLL`. -/
  | roll
  /-- `OP_ROT`. -/
  | rot
  /-- `OP_SWAP`. -/
  | swap
  /-- `OP_TUCK`. -/
  | tuck
  /-- `OP_CAT`, `OP_SUBSTR`, `OP_LEFT`, `OP_RIGHT`, `OP_INVERT`, `OP_AND`,
  `OP_OR`, `OP_XOR`, `OP_2MUL`, `OP_2DIV`, `OP_MUL`, `OP_DIV`, `OP_MOD`,
  `OP_LSHIFT`, `OP_RSHIFT`: fail even in an unexecuted branch. -/
  | disabled
  /-- `OP_SIZE`. -/
  | size
  /-- `OP_EQUAL` (`verify = false`) and `OP_EQUALVERIFY` (`verify = true`). -/
  | equal (verify : Bool)
  /-- `OP_1ADD`. -/
  | oneAdd
  /-- `OP_1SUB`. -/
  | oneSub
  /-- `OP_NEGATE`. -/
  | negate
  /-- `OP_ABS`. -/
  | abs
  /-- `OP_NOT`. -/
  | not
  /-- `OP_0NOTEQUAL`. -/
  | zeroNotEqual
  /-- `OP_ADD`. -/
  | add
  /-- `OP_SUB`. -/
  | sub
  /-- `OP_BOOLAND`. -/
  | boolAnd
  /-- `OP_BOOLOR`. -/
  | boolOr
  /-- `OP_NUMEQUAL` (`verify = false`) and `OP_NUMEQUALVERIFY`
  (`verify = true`). -/
  | numEqual (verify : Bool)
  /-- `OP_NUMNOTEQUAL`. -/
  | numNotEqual
  /-- `OP_LESSTHAN`. -/
  | lessThan
  /-- `OP_GREATERTHAN`. -/
  | greaterThan
  /-- `OP_LESSTHANOREQUAL`. -/
  | lessThanOrEqual
  /-- `OP_GREATERTHANOREQUAL`. -/
  | greaterThanOrEqual
  /-- `OP_MIN`. -/
  | min
  /-- `OP_MAX`. -/
  | max
  /-- `OP_WITHIN`. -/
  | within
  /-- `OP_RIPEMD160`. -/
  | ripemd160
  /-- `OP_SHA1`. -/
  | sha1
  /-- `OP_SHA256`. -/
  | sha256
  /-- `OP_HASH160`. -/
  | hash160
  /-- `OP_HASH256`. -/
  | hash256
  /-- `OP_CODESEPARATOR`. -/
  | codeSeparator
  /-- `OP_CHECKSIG` (`verify = false`) and `OP_CHECKSIGVERIFY`
  (`verify = true`). -/
  | checkSig (verify : Bool)
  /-- `OP_CHECKMULTISIG` (`verify = false`) and `OP_CHECKMULTISIGVERIFY`
  (`verify = true`). -/
  | checkMultiSig (verify : Bool)
  /-- `OP_CHECKSIGADD` (BIP342; a bad opcode before tapscript). -/
  | checkSigAdd
  deriving DecidableEq, Repr

namespace Opcode

/-- The meaning of the named opcodes `0x61..0xba`. -/
private def ofNamedByte : Nat → Opcode
  | 0x61 => .nop | 0x62 => .invalid | 0x63 => .opIf false | 0x64 => .opIf true
  | 0x65 => .verIf | 0x66 => .verIf | 0x67 => .opElse | 0x68 => .endIf
  | 0x69 => .verify | 0x6a => .opReturn
  | 0x6b => .toAltStack | 0x6c => .fromAltStack | 0x6d => .twoDrop | 0x6e => .twoDup
  | 0x6f => .threeDup | 0x70 => .twoOver | 0x71 => .twoRot | 0x72 => .twoSwap
  | 0x73 => .ifDup | 0x74 => .depth | 0x75 => .drop | 0x76 => .dup | 0x77 => .nip
  | 0x78 => .over | 0x79 => .pick | 0x7a => .roll | 0x7b => .rot | 0x7c => .swap
  | 0x7d => .tuck
  | 0x7e => .disabled | 0x7f => .disabled | 0x80 => .disabled | 0x81 => .disabled
  | 0x82 => .size
  | 0x83 => .disabled | 0x84 => .disabled | 0x85 => .disabled | 0x86 => .disabled
  | 0x87 => .equal false | 0x88 => .equal true | 0x89 => .invalid | 0x8a => .invalid
  | 0x8b => .oneAdd | 0x8c => .oneSub | 0x8d => .disabled | 0x8e => .disabled
  | 0x8f => .negate | 0x90 => .abs | 0x91 => .not | 0x92 => .zeroNotEqual
  | 0x93 => .add | 0x94 => .sub
  | 0x95 => .disabled | 0x96 => .disabled | 0x97 => .disabled | 0x98 => .disabled
  | 0x99 => .disabled
  | 0x9a => .boolAnd | 0x9b => .boolOr | 0x9c => .numEqual false | 0x9d => .numEqual true
  | 0x9e => .numNotEqual | 0x9f => .lessThan | 0xa0 => .greaterThan
  | 0xa1 => .lessThanOrEqual | 0xa2 => .greaterThanOrEqual | 0xa3 => .min | 0xa4 => .max
  | 0xa5 => .within
  | 0xa6 => .ripemd160 | 0xa7 => .sha1 | 0xa8 => .sha256 | 0xa9 => .hash160
  | 0xaa => .hash256 | 0xab => .codeSeparator
  | 0xac => .checkSig false | 0xad => .checkSig true
  | 0xae => .checkMultiSig false | 0xaf => .checkMultiSig true
  | 0xb0 => .upgradableNop | 0xb1 => .checkLockTimeVerify | 0xb2 => .checkSequenceVerify
  | 0xb3 => .upgradableNop | 0xb4 => .upgradableNop | 0xb5 => .upgradableNop
  | 0xb6 => .upgradableNop | 0xb7 => .upgradableNop | 0xb8 => .upgradableNop
  | 0xb9 => .upgradableNop | 0xba => .checkSigAdd
  | _ => .invalid

/-- The meaning of an opcode byte (`script.h:65-212`). `0x00..0x4e` push data,
`0x4f` and `0x51..0x60` push `-1` and `1..16`, `0x50` is `OP_RESERVED`, and
the bytes from `0xbb` on are undefined. -/
def ofByte (byte : UInt8) : Opcode :=
  let n := byte.toNat
  if n ≤ 0x4e then .pushData
  else if n = 0x4f then .pushNumber (-1)
  else if n = 0x50 then .invalid
  else if n ≤ 0x60 then .pushNumber ((n : Int) - 0x50)
  else ofNamedByte n

/-- The opcodes Core evaluates even in an unexecuted branch because their
bytes lie in `OP_IF..OP_ENDIF` (`interpreter.cpp:482`). -/
def isConditional : Opcode → Bool
  | .opIf _ | .verIf | .opElse | .endIf => true
  | _ => false

/-- The bytes of the fifteen opcodes disabled since 2010
(`interpreter.cpp:456-471`). -/
def disabledBytes : List Nat :=
  [0x7e, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x85, 0x86, 0x8d, 0x8e, 0x95, 0x96, 0x97, 0x98, 0x99]

/-- The opcodes disabled since 2010 (`interpreter.cpp:456-471`). -/
def isDisabled : Opcode → Bool
  | .disabled => true
  | _ => false

private theorem ofByte_isConditional_table :
    ∀ n < 256, (ofByte (UInt8.ofNat n)).isConditional = decide (0x63 ≤ n ∧ n ≤ 0x68) := by
  decide +kernel

private theorem ofByte_isDisabled_table :
    ∀ n < 256, (ofByte (UInt8.ofNat n)).isDisabled = decide (n ∈ disabledBytes) := by
  decide +kernel

/-- Exactly the bytes `0x63..0x68` (`OP_IF` through `OP_ENDIF`) mean a
conditional opcode. -/
theorem ofByte_isConditional (byte : UInt8) :
    (ofByte byte).isConditional = true ↔ 0x63 ≤ byte.toNat ∧ byte.toNat ≤ 0x68 := by
  have h := ofByte_isConditional_table byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat] at h
  simp [h]

/-- Exactly the bytes of `OP_CAT`, `OP_SUBSTR`, `OP_LEFT`, `OP_RIGHT`,
`OP_INVERT`, `OP_AND`, `OP_OR`, `OP_XOR`, `OP_2MUL`, `OP_2DIV`, `OP_MUL`,
`OP_DIV`, `OP_MOD`, `OP_LSHIFT` and `OP_RSHIFT` mean a disabled opcode. -/
theorem ofByte_isDisabled (byte : UInt8) :
    (ofByte byte).isDisabled = true ↔ byte.toNat ∈ disabledBytes := by
  have h := ofByte_isDisabled_table byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat] at h
  simp [h]

/-- The small integer a `pushNumber` meaning pushes, and `none` otherwise. -/
def pushedNumber? : Opcode → Option Int
  | .pushNumber n => some n
  | _ => none

private theorem ofByte_pushedNumber_table :
    ∀ n < 256, ((ofByte (UInt8.ofNat n)).pushedNumber?).all
      (fun v => decide (-1 ≤ v ∧ v ≤ 16)) = true := by
  decide +kernel

/-- A byte that means a small-integer push pushes a value from `-1` to `16`. -/
theorem ofByte_eq_pushNumber {byte : UInt8} {n : Int} (h : ofByte byte = .pushNumber n) :
    -1 ≤ n ∧ n ≤ 16 := by
  have t := ofByte_pushedNumber_table byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat, h] at t
  simpa [pushedNumber?] using t

end Opcode

end BtcVerified.Script
