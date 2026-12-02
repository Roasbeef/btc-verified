import Tests.ScriptInterpreter.CoreHarness

/-!
  # Script interpreter tests

  Two kinds of checks on `BtcLean.Script.eval`, all run at build time:

  1. Hand-written cases for each opcode family and each resource limit,
     including the signature opcodes through small test checkers, the
     script code handed to the checker (code separators and
     `FindAndDelete`), and the tapscript rules.
  2. Bitcoin Core's `script_tests.json` (v28.0, sha256
     `195d1ae4c1701ffa4e4b0ac14ba2b451da0e73fb22292656cd0f2196a78010db`) on the
     plain legacy path; see `Tests/ScriptInterpreter/CoreHarness.lean` for the
     selection rule. Of the 1,207 tests, 107 carry a witness and 1,100 are
     embedded; 767 are selected (133 need a policy flag, which `eval` does
     not take, 173 contain a signature opcode, 26 are P2SH spends, 1 is a
     witness program). All 767 verdicts and all 767 error names agree with
     Core. All 1,207 tests run under their full flags in
     `Tests/ScriptSpend.lean`.

  The checker queries a run asks (`evalQueries`) are pinned down by
  hand-written cases too.

  Stacks are written top element first.
-/

namespace Tests.ScriptInterpreter

open BtcLean.Script

set_option linter.hashCommand false

/-- Bytes from a hexadecimal string. -/
def hex (s : String) : List UInt8 := (parseHex s.toList).getD []

/-- Evaluate a script written in Core's notation (an unparsable script is
the empty script, which the tests below never rely on). -/
def ev (src : String) (stack : List (List UInt8) := []) (flags : Flags := .all)
    (sigVersion : SigVersion := .base) (checker : SignatureChecker := .rejectAll)
    (weight : Int := 0) : Except ScriptError (List (List UInt8)) :=
  eval flags sigVersion checker weight ((assemble src).getD []) stack

/-- Evaluate raw script bytes. -/
def evBytes (script : List UInt8) (stack : List (List UInt8) := []) (flags : Flags := .all)
    (sigVersion : SigVersion := .base) (checker : SignatureChecker := .rejectAll)
    (weight : Int := 0) : Except ScriptError (List (List UInt8)) :=
  eval flags sigVersion checker weight script stack

/-- The evaluation succeeded with exactly this final stack. -/
def okWith (r : Except ScriptError (List (List UInt8))) (stack : List (List UInt8)) : Bool :=
  match r with
  | .ok s => s == stack
  | .error _ => false

/-- The evaluation failed with exactly this error. -/
def failsWith (r : Except ScriptError (List (List UInt8))) (e : ScriptError) : Bool :=
  match r with
  | .ok _ => false
  | .error e' => e' == e

/-- The evaluation succeeded. -/
def succeeds (r : Except ScriptError (List (List UInt8))) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

/-- A 10,000-byte script of pushes: 131 pushes of 75 bytes and 44 `OP_0`s. -/
def maxSizeScript : List UInt8 :=
  (List.replicate 131 (0x4b :: List.replicate 75 7)).flatten ++ List.replicate 44 0x00

/-! ## Pushes -/

#guard okWith (ev "0") [[]]
#guard okWith (ev "-1") [[0x81]]
#guard okWith (ev "1 16") [[16], [1]]
#guard okWith (evBytes [0x03, 1, 2, 3]) [[1, 2, 3]]
#guard okWith (evBytes [0x4c, 0x02, 7, 8]) [[7, 8]]
#guard okWith (evBytes [0x4d, 0x01, 0x00, 9]) [[9]]
#guard okWith (evBytes [0x4e, 0x01, 0x00, 0x00, 0x00, 9]) [[9]]
-- A zero-length PUSHDATA is a valid push of the empty string.
#guard okWith (evBytes [0x4c, 0x00]) [[]]
-- 520 bytes is the largest element; 521 fails, even in a skipped branch.
#guard okWith (evBytes ([0x4d, 0x08, 0x02] ++ List.replicate 520 7)) [List.replicate 520 7]
#guard failsWith (evBytes ([0x4d, 0x09, 0x02] ++ List.replicate 521 7)) .pushSize
#guard failsWith (evBytes ([0x00, 0x63, 0x4d, 0x09, 0x02] ++ List.replicate 521 7 ++ [0x68]))
  .pushSize
-- A truncated push fails when it is reached, not before.
#guard failsWith (evBytes [0x51, 0x02, 0x01]) .badOpcode
#guard failsWith (evBytes [0x6a, 0x02, 0x01]) .opReturn
#guard failsWith (evBytes [0x4c]) .badOpcode

/-! ## Control flow -/

#guard okWith (ev "1 IF 2 ELSE 3 ENDIF") [[2]]
#guard okWith (ev "0 IF 2 ELSE 3 ENDIF") [[3]]
#guard okWith (ev "0 NOTIF 2 ELSE 3 ENDIF") [[2]]
#guard okWith (ev "1 IF 0 IF 2 ELSE 3 ENDIF ELSE 4 ENDIF") [[3]]
#guard okWith (ev "0 IF 0 IF 2 ELSE 3 ENDIF ELSE 4 ENDIF") [[4]]
-- ELSE may repeat; each toggles the branch.
#guard okWith (ev "1 IF 2 ELSE 3 ELSE 4 ENDIF") [[4], [2]]
#guard failsWith (ev "1 IF") .unbalancedConditional
#guard failsWith (ev "ELSE") .unbalancedConditional
#guard failsWith (ev "ENDIF") .unbalancedConditional
#guard failsWith (ev "IF 1 ENDIF") .unbalancedConditional
-- Skipped branches: other opcodes are skipped, VERIF/VERNOTIF and the
-- disabled opcodes still fail.
#guard okWith (ev "0 IF RETURN VER RESERVED 0xba 0xff ENDIF") []
#guard failsWith (ev "0 IF VERIF ENDIF") .badOpcode
#guard failsWith (ev "0 IF VERNOTIF ENDIF") .badOpcode
#guard failsWith (ev "0 IF CAT ENDIF") .disabledOpcode
#guard failsWith (ev "0 IF MUL ENDIF") .disabledOpcode
#guard failsWith (ev "RETURN") .opReturn
#guard failsWith (ev "VER") .badOpcode
#guard failsWith (ev "RESERVED") .badOpcode
#guard failsWith (ev "RESERVED1") .badOpcode
#guard failsWith (evBytes [0xff]) .badOpcode
#guard okWith (ev "1 VERIFY") []
#guard failsWith (ev "0 VERIFY") .verify
#guard failsWith (ev "VERIFY") .invalidStackOperation
-- Any IF argument works outside tapscript, MINIMALIF being policy there.
#guard okWith (ev "2 IF 1 ENDIF" (sigVersion := .witnessV0)) [[1]]
#guard failsWith (ev "2 IF 1 ENDIF" (sigVersion := .tapscript)) .tapscriptMinimalIf
#guard okWith (ev "1 IF 1 ENDIF" (sigVersion := .tapscript)) [[1]]
#guard failsWith (evBytes [0x01, 0x00, 0x63, 0x68] (sigVersion := .tapscript)) .tapscriptMinimalIf

/-! ## NOPs and lock times -/

#guard okWith (ev "NOP NOP1 NOP4 NOP5 NOP6 NOP7 NOP8 NOP9 NOP10") []
-- Without BIP65/BIP112 the lock-time opcodes are NOPs, even on an empty stack.
#guard okWith (ev "CHECKLOCKTIMEVERIFY CHECKSEQUENCEVERIFY" (flags := .none)) []
#guard failsWith (ev "CHECKLOCKTIMEVERIFY") .invalidStackOperation

/-- A checker that accepts lock times and sequences up to 100. -/
def lockChecker : SignatureChecker :=
  { SignatureChecker.rejectAll with checkLockTime := (· ≤ 100), checkSequence := (· ≤ 100) }

#guard okWith (ev "100 CHECKLOCKTIMEVERIFY" (checker := lockChecker)) [[100]]
#guard failsWith (ev "101 CHECKLOCKTIMEVERIFY" (checker := lockChecker)) .unsatisfiedLockTime
#guard failsWith (ev "-1 CHECKLOCKTIMEVERIFY" (checker := lockChecker)) .negativeLockTime
-- Five-byte operands are accepted, six are not.
#guard failsWith (evBytes [0x05, 0, 0, 0, 0, 1, 0xb1] (checker := lockChecker))
  .unsatisfiedLockTime
#guard failsWith (evBytes [0x06, 1, 0, 0, 0, 0, 0, 0xb1] (checker := lockChecker))
  .invalidNumber
#guard okWith (ev "100 CHECKSEQUENCEVERIFY" (checker := lockChecker)) [[100]]
-- The disable bit makes CHECKSEQUENCEVERIFY a NOP.
#guard okWith (evBytes [0x05, 0, 0, 0, 0x80, 0, 0xb2]) [[0, 0, 0, 0x80, 0]]
#guard failsWith (evBytes [0x05, 0, 0, 0, 0x40, 0, 0xb2]) .unsatisfiedLockTime
#guard failsWith (ev "-1 CHECKSEQUENCEVERIFY") .negativeLockTime

/-! ## Stack operations -/

#guard okWith (ev "1 2 TOALTSTACK 3 FROMALTSTACK") [[2], [3], [1]]
#guard failsWith (ev "FROMALTSTACK") .invalidAltstackOperation
#guard okWith (ev "1 2 3 2DROP") [[1]]
#guard okWith (ev "1 2 2DUP") [[2], [1], [2], [1]]
#guard okWith (ev "1 2 3 3DUP") [[3], [2], [1], [3], [2], [1]]
#guard okWith (ev "1 2 3 4 2OVER") [[2], [1], [4], [3], [2], [1]]
#guard okWith (ev "1 2 3 4 5 6 2ROT") [[2], [1], [6], [5], [4], [3]]
#guard okWith (ev "1 2 3 4 2SWAP") [[2], [1], [4], [3]]
#guard okWith (ev "0 IFDUP 1 IFDUP") [[1], [1], []]
#guard okWith (ev "1 1 DEPTH") [[2], [1], [1]]
#guard okWith (ev "1 2 DROP") [[1]]
#guard okWith (ev "1 DUP") [[1], [1]]
#guard okWith (ev "1 2 NIP") [[2]]
#guard okWith (ev "1 2 OVER") [[1], [2], [1]]
#guard okWith (ev "1 2 3 2 PICK") [[1], [3], [2], [1]]
#guard okWith (ev "1 2 3 2 ROLL") [[1], [3], [2]]
#guard okWith (ev "1 2 3 0 ROLL") [[3], [2], [1]]
#guard failsWith (ev "1 2 3 3 PICK") .invalidStackOperation
#guard failsWith (ev "1 2 3 -1 PICK") .invalidStackOperation
#guard failsWith (ev "1 PICK") .invalidStackOperation
#guard okWith (ev "1 2 3 ROT") [[1], [3], [2]]
#guard okWith (ev "1 2 SWAP") [[1], [2]]
#guard okWith (ev "1 2 TUCK") [[2], [1], [2]]
#guard failsWith (ev "1 2ROT") .invalidStackOperation

/-! ## Splice, bitwise and arithmetic -/

#guard okWith (ev "'abc' SIZE") [[3], "abc".toUTF8.toList]
#guard okWith (ev "1 1 EQUAL") [[1]]
#guard okWith (ev "1 0x01 0x00 EQUAL") [[]]
#guard okWith (ev "1 1 EQUALVERIFY") []
#guard failsWith (ev "1 2 EQUALVERIFY") .equalVerify
-- Numerically equal but byte-different operands.
#guard okWith (ev "1 0x02 0x0100 NUMEQUAL") [[1]]
#guard okWith (ev "2 1ADD 2 1SUB 2 NEGATE -2 ABS 0 NOT 7 0NOTEQUAL")
  [[1], [1], [2], [0x82], [1], [3]]
#guard okWith (ev "2 3 ADD 2 3 SUB") [[0x81], [5]]
#guard okWith (ev "1 0 BOOLAND 1 0 BOOLOR") [[1], []]
#guard okWith (ev "2 3 LESSTHAN 2 3 GREATERTHAN 3 3 LESSTHANOREQUAL 2 3 GREATERTHANOREQUAL")
  [[], [1], [], [1]]
#guard okWith (ev "2 3 MIN 2 3 MAX 2 3 NUMNOTEQUAL") [[1], [3], [2]]
#guard failsWith (ev "2 3 NUMEQUALVERIFY") .numEqualVerify
#guard okWith (ev "1 0 2 WITHIN 2 0 2 WITHIN") [[], [1]]
-- Results may exceed the 4-byte operand range, but cannot be operands.
#guard okWith (ev "0x04 0xffffff7f 1ADD") [[0, 0, 0, 0x80, 0]]
#guard failsWith (ev "0x04 0xffffff7f 1ADD 1ADD") .invalidNumber
#guard failsWith (ev "0x05 0x0000000000 1ADD") .invalidNumber
-- Non-minimal operands are accepted (MINIMALDATA is policy).
#guard okWith (ev "0x02 0x0100 1ADD") [[2]]
#guard failsWith (ev "1 ADD") .invalidStackOperation
#guard failsWith (ev "2 2MUL") .disabledOpcode

/-! ## Hashes -/

#guard okWith (ev "0 RIPEMD160") [hex "9c1185a5c5e9fc54612808977ee8f548b2258d31"]
#guard okWith (ev "0 SHA1") [hex "da39a3ee5e6b4b0d3255bfef95601890afd80709"]
#guard okWith (ev "0 SHA256")
  [hex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"]
#guard okWith (ev "0 HASH160") [hex "b472a266d0bd89c13706a4132ccfb16f7c3b9fcb"]
#guard okWith (ev "0 HASH256")
  [hex "5df6e0e2761359d30a8275058e299fcc0381534545f55cf43e41983f5d4c9456"]

/-! ## Limits -/

-- 10,000 bytes is the largest legacy or witness v0 script; tapscript has no
-- such limit.
#guard succeeds (evBytes (maxSizeScript ++ []))
#guard maxSizeScript.length == 10000
#guard failsWith (evBytes (maxSizeScript ++ [0x00])) .scriptSize
#guard failsWith (evBytes (maxSizeScript ++ [0x00]) (sigVersion := .witnessV0)) .scriptSize
#guard okWith (evBytes (List.replicate 10001 0x61) (sigVersion := .tapscript)) []
-- 201 non-push opcodes, counted even when skipped; pushes do not count.
#guard okWith (evBytes (List.replicate 201 0x61)) []
#guard failsWith (evBytes (List.replicate 202 0x61)) .opCount
#guard failsWith (evBytes ([0x00, 0x63] ++ List.replicate 200 0x61 ++ [0x68])) .opCount
#guard okWith (evBytes (List.replicate 300 0x51 ++ List.replicate 201 0x75)) (List.replicate 99 [1])
#guard okWith (evBytes (List.replicate 202 0x61) (sigVersion := .tapscript)) []
-- 1,000 elements on the stack and altstack together.
#guard okWith (evBytes (List.replicate 1000 0x51)) (List.replicate 1000 [1])
#guard failsWith (evBytes (List.replicate 1001 0x51)) .stackSize
#guard failsWith (evBytes (List.replicate 500 0x51 ++ [0x6b] ++ List.replicate 501 0x51))
  .stackSize
-- An oversized input stack is only noticed after the first opcode.
#guard okWith (evBytes [] (List.replicate 1001 [])) (List.replicate 1001 [])
#guard failsWith (evBytes [0x61] (List.replicate 1001 [])) .stackSize

/-! ## Signature opcodes -/

/-- An ECDSA checker that accepts exactly when the signature equals the key,
and a Schnorr checker that accepts 64-byte signatures and reports every other
length as a size error. -/
def equalityChecker : SignatureChecker :=
  { SignatureChecker.rejectAll with
    checkEcdsa := fun sig pubkey _ _ => sig == pubkey
    checkSchnorr := fun sig _ _ => if sig.length == 64 then .ok () else .error .schnorrSigSize }

/-- A checker whose Schnorr check fails with the given error. -/
def schnorrFailChecker (e : ScriptError) : SignatureChecker :=
  { SignatureChecker.rejectAll with checkSchnorr := fun _ _ _ => .error e }

#guard okWith (ev "1 1 CHECKSIG" (checker := equalityChecker) (flags := .none)) [[1]]
#guard okWith (ev "1 2 CHECKSIG" (checker := equalityChecker) (flags := .none)) [[]]
#guard okWith (ev "1 1 CHECKSIGVERIFY" (checker := equalityChecker) (flags := .none)) []
#guard failsWith (ev "1 2 CHECKSIGVERIFY" (checker := equalityChecker) (flags := .none))
  .checkSigVerify
#guard failsWith (ev "1 CHECKSIG") .invalidStackOperation
-- Under DERSIG a non-empty non-DER signature aborts; without it, it is false.
#guard failsWith (ev "1 1 CHECKSIG") .sigDer
#guard okWith (ev "1 1 CHECKSIG" (flags := .none)) [[]]
#guard okWith (ev "0 1 CHECKSIG") [[]]
#guard okWith (ev "0x09 0x300602010102010101 1 CHECKSIG") [[]]
-- 2-of-3 multisig: keys and signatures are matched top down, in order.
#guard okWith (ev "0 1 2 2 1 2 3 3 CHECKMULTISIG" (checker := equalityChecker) (flags := .none))
  [[1]]
#guard okWith (ev "0 2 1 2 1 2 3 3 CHECKMULTISIG" (checker := equalityChecker) (flags := .none))
  [[]]
#guard okWith (ev "0 0 0 CHECKMULTISIG") [[1]]
#guard failsWith (ev "0 0 CHECKMULTISIG") .invalidStackOperation
#guard failsWith (ev "1 0 0 CHECKMULTISIG") .sigNullDummy
#guard okWith (ev "1 0 0 CHECKMULTISIG" (flags := .none)) [[1]]
#guard okWith (ev "0 0 0 CHECKMULTISIGVERIFY 0 0 0 CHECKMULTISIGVERIFY") []
#guard okWith (ev "0 1 1 1 1 CHECKMULTISIGVERIFY" (checker := equalityChecker) (flags := .none)) []
#guard failsWith (ev "0 1 1 2 1 CHECKMULTISIGVERIFY" (checker := equalityChecker)
  (flags := .none)) .checkMultiSigVerify
#guard failsWith (ev "0 0 21 CHECKMULTISIG") .pubkeyCount
#guard failsWith (ev "0 -1 CHECKMULTISIG") .pubkeyCount
#guard failsWith (ev "0 2 1 1 CHECKMULTISIG") .sigCount
-- Each CHECKMULTISIG counts its keys towards the opcode limit.
#guard okWith (evBytes (List.replicate 180 0x61 ++ [0x00, 0x00] ++ List.replicate 20 0x51 ++
  [0x01, 20, 0xae])) [[1]]
#guard failsWith (evBytes (List.replicate 181 0x61 ++ [0x00, 0x00] ++ List.replicate 20 0x51 ++
  [0x01, 20, 0xae])) .opCount

/-- An ECDSA checker that accepts exactly when the script code is the given
bytes. -/
def scriptCodeChecker (expected : List UInt8) : SignatureChecker :=
  { SignatureChecker.rejectAll with checkEcdsa := fun _ _ code _ => code == expected }

-- The script code starts after the last executed OP_CODESEPARATOR; in legacy
-- scripts the signature's push is deleted from it, in witness v0 it is not.
#guard okWith (ev "'s' 'k' CODESEPARATOR 's' DROP CHECKSIG" (flags := .none)
  (checker := scriptCodeChecker [0x75, 0xac])) [[1]]
#guard okWith (ev "'s' 'k' CODESEPARATOR 's' DROP CHECKSIG" (flags := .none)
  (sigVersion := .witnessV0) (checker := scriptCodeChecker [0x01, 0x73, 0x75, 0xac])) [[1]]
#guard okWith (ev "'s' 'k' 1 IF CODESEPARATOR ENDIF CHECKSIG" (flags := .none)
  (checker := scriptCodeChecker [0x68, 0xac])) [[1]]
-- A skipped separator does not move the start; the deletion is token-aligned.
#guard okWith (ev "'s' 'k' 0 IF CODESEPARATOR ENDIF CHECKSIG" (flags := .none)
  (checker := scriptCodeChecker [0x01, 0x6b, 0x00, 0x63, 0xab, 0x68, 0xac])) [[1]]
#guard okWith (ev "0x02 0x0173 DROP 'k' CHECKSIG" (flags := .none) (stack := [[0x73]])
  (checker := scriptCodeChecker [0x02, 0x01, 0x73, 0x75, 0x01, 0x6b, 0xac])) [[1]]
-- An empty signature is pushed as OP_0, so it deletes every OP_0.
#guard okWith (ev "0 'k' CODESEPARATOR 0 DROP CHECKSIG" (flags := .none)
  (checker := scriptCodeChecker [0x75, 0xac])) [[1]]
-- CHECKMULTISIG deletes every signature before checking any.
#guard okWith (ev "0 'a' 'b' 2 'k' 'l' 2 CODESEPARATOR 'a' 'b' 2DROP CHECKMULTISIG"
  (flags := .none) (checker := scriptCodeChecker [0x6d, 0xae])) [[1]]

/-! ## Tapscript -/

/-- A 64-byte signature and a 32-byte key. -/
def schnorrSig : List UInt8 := List.replicate 64 1

/-- A 32-byte x-only key. -/
def xOnlyKey : List UInt8 := List.replicate 32 2

#guard okWith (evBytes [0xac] [xOnlyKey, schnorrSig] (sigVersion := .tapscript)
  (checker := equalityChecker) (weight := 50)) [[1]]
-- A non-empty signature costs 50 units of budget.
#guard failsWith (evBytes [0xac] [xOnlyKey, schnorrSig] (sigVersion := .tapscript)
  (checker := equalityChecker) (weight := 49)) .tapscriptValidationWeight
-- An invalid non-empty signature aborts with the checker's error; an empty
-- one pushes false.
#guard failsWith (evBytes [0xac] [xOnlyKey, [1]] (sigVersion := .tapscript)
  (checker := equalityChecker) (weight := 50)) .schnorrSigSize
#guard failsWith (evBytes [0xac] [xOnlyKey, schnorrSig] (sigVersion := .tapscript)
  (checker := schnorrFailChecker .schnorrSigHashType) (weight := 50)) .schnorrSigHashType
#guard failsWith (evBytes [0xba] [xOnlyKey, [5], schnorrSig] (sigVersion := .tapscript)
  (checker := schnorrFailChecker .schnorrSig) (weight := 50)) .schnorrSig
#guard okWith (evBytes [0xac] [xOnlyKey, []] (sigVersion := .tapscript)) [[]]
-- An empty key aborts; an unknown key type succeeds for a non-empty signature.
#guard failsWith (evBytes [0xac] [[], []] (sigVersion := .tapscript)) .pubkeyType
#guard okWith (evBytes [0xac] [[2], [1]] (sigVersion := .tapscript) (weight := 50)) [[1]]
-- CHECKSIGADD adds the outcome to the number.
#guard okWith (evBytes [0xba] [xOnlyKey, [5], schnorrSig] (sigVersion := .tapscript)
  (checker := equalityChecker) (weight := 50)) [[6]]
#guard okWith (evBytes [0xba] [xOnlyKey, [5], []] (sigVersion := .tapscript)) [[5]]
#guard failsWith (evBytes [0xba] [xOnlyKey, [5], []]) .badOpcode
#guard failsWith (ev "0 0 0 CHECKMULTISIG" (sigVersion := .tapscript)) .tapscriptCheckMultiSig

/-! ## Checker queries

`evalQueries` lists the checker calls a run makes. These cases pin the list
down for each kind of call, including an `OP_CHECKMULTISIG` walk whose
queries depend on the checker's answers. -/

/-- The checker queries of a script written in Core's notation. -/
def qs (src : String) (stack : List (List UInt8) := []) (flags : Flags := .all)
    (sigVersion : SigVersion := .base) (checker : SignatureChecker := .rejectAll)
    (weight : Int := 0) : List Query :=
  evalQueries flags sigVersion checker weight ((assemble src).getD []) stack

/-- The signature and key of each ECDSA query, in order. -/
def ecdsaPairs (queries : List Query) : List (List UInt8 × List UInt8) :=
  queries.filterMap fun
    | .ecdsa sig key _ _ => some (sig, key)
    | _ => none

#guard qs "1 2 ADD 3 EQUAL" == []
-- Lock times: asked only with BIP65/BIP112 on and a non-negative operand, and
-- for CSV only with the disable bit clear.
#guard qs "100 CHECKLOCKTIMEVERIFY" == [.lockTime 100]
#guard qs "100 CHECKLOCKTIMEVERIFY" (flags := .none) == []
#guard qs "-1 CHECKLOCKTIMEVERIFY" == []
#guard qs "100 CHECKSEQUENCEVERIFY" == [.sequence 100]
#guard evalQueries .all .base .rejectAll 0 [0x05, 0, 0, 0, 0x80, 0, 0xb2] [] == []
-- A skipped branch asks nothing.
#guard qs "0 IF 100 CHECKLOCKTIMEVERIFY ENDIF" == []
-- ECDSA: asked with the script code, after the DER check under DERSIG.
#guard qs "1 2 CHECKSIG" (flags := .none) == [.ecdsa [1] [2] [0x51, 0x52, 0xac] .base]
#guard qs "1 2 CHECKSIG" == []
-- The run stops at the first failure: the second check is never asked.
#guard qs "1 2 CHECKSIGVERIFY 3 4 CHECKSIG" (flags := .none) ==
  [.ecdsa [1] [2] [0x51, 0x52, 0xad, 0x53, 0x54, 0xac] .base]
#guard (qs "1 2 CHECKSIGVERIFY 3 4 CHECKSIG" (flags := .none)
  (checker := { SignatureChecker.rejectAll with checkEcdsa := fun _ _ _ _ => true })).length == 2
-- 2-of-3 multisig: the walk asks (2, 3), (2, 2), (1, 1) when keys 2 and 1
-- verify, and stops after (2, 3), (2, 2) when nothing verifies.
#guard ecdsaPairs (qs "0 1 2 2 1 2 3 3 CHECKMULTISIG" (checker := equalityChecker)
  (flags := .none)) == [([2], [3]), ([2], [2]), ([1], [1])]
#guard ecdsaPairs (qs "0 1 2 2 1 2 3 3 CHECKMULTISIG" (flags := .none)) ==
  [([2], [3]), ([2], [2])]
#guard (qs "0 1 2 2 1 2 3 3 CHECKMULTISIG" (flags := .none)).length == 2
-- Tapscript: one Schnorr query for a non-empty signature under a 32-byte key
-- within the budget.
#guard evalQueries .all .tapscript equalityChecker 50 [0xac] [xOnlyKey, schnorrSig] ==
  [.schnorr schnorrSig xOnlyKey 0xFFFFFFFF]
#guard evalQueries .all .tapscript equalityChecker 49 [0xac] [xOnlyKey, schnorrSig] == []
#guard evalQueries .all .tapscript equalityChecker 50 [0xac] [xOnlyKey, []] == []
#guard evalQueries .all .tapscript equalityChecker 50 [0xac] [[2], [1]] == []

/-! ## Bitcoin Core's script tests -/

#guard CoreVectors.sourceTestCount == 1207
#guard coreEntries.length == 1100
#guard exclusionCounts == [("unmodelled policy flag", 133), ("signature opcode", 173),
  ("P2SH spend", 26), ("witness program", 1), ("does not assemble", 0)]
#guard selectedEntries.length == 767
#guard (outcomes.filter fun (_, expected, _) => expected == "OK").length == 467
#guard verdictMismatches.isEmpty
#guard errorMismatches.isEmpty

end Tests.ScriptInterpreter
