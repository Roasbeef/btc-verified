import Tests.CoreCpp.Vectors
import Tests.ScriptSpend.Harness
import BtcLean.Script.Interpreter.FindAndDelete
import BtcLean.Script.Taproot
import BtcLean.Crypto.Hash160

/-!
  # Verify-side cases of Bitcoin Core's C++-only script tests

  Bitcoin Core `v28.0` tests scripts in four C++ files that no JSON file
  drives (`src/test/script_tests.cpp`, `script_p2sh_tests.cpp`,
  `multisig_tests.cpp`, `sighash_tests.cpp`; the table in `Tests/README.md`
  lists every test case in them, its class, and the rows run here). This
  module transcribes the cases that exercise script verification, each
  assertion with the same inputs and the same expected result or error:

  * `script_FindAndDelete`: 16 cases, each asserting the number of deletions
    and the resulting script, against `findAndDelete`. The function returns
    only the script; the number of deletions is the number of bytes removed
    divided by the pattern's length, since every deletion removes one copy of
    the pattern.
  * `script_p2sh_tests` `norecurse`, `switchover` and `is`; `script_tests`
    `script_PushData`, `script_cltv_truncated`,
    `script_IsPushOnly_on_invalid_scripts`, `compute_tapbranch`,
    `compute_tapleaf`: deterministic, run as build-time `#guard`s.
  * `script_standard_push`: 67,521 verifications; run by `lake test`
    (`check`), since the loop is too long for elaboration.
  * The tests that draw random keys and sign (`script_p2sh_tests` `sign`,
    `multisig_verify`, `script_CHECKMULTISIG12`, `script_CHECKMULTISIG23`) run
    on 107 rows that `Tests/CoreCpp/generate.py` derives with fixed keys,
    following Core's construction. Those rows are ours, not Core's bytes.

  Every group asserts its exact row count, so a dropped row fails.
-/

set_option linter.hashCommand false

namespace Tests.CoreCpp

open BtcLean BtcLean.Script Tests.ScriptSpend Tests.ScriptInterpreter

/-! ## `script_FindAndDelete` -/

/-- One case: the script, the pattern, the expected script and the expected
number of deletions, all in hexadecimal except the count. -/
abbrev FindAndDeleteCase := String × String × String × Nat

/-- The cases of `script_FindAndDelete`, in source order. `CScript() << OP_n`
is the opcode byte; `ScriptFromHex` is the hex itself. -/
def findAndDeleteCases : List FindAndDeleteCase := [
  ("5152", "", "5152", 0),
  ("515253", "52", "5153", 1),
  ("535153535453", "53", "5154", 4),
  ("0302ff03", "0302ff03", "", 1),
  ("0302ff030302ff03", "0302ff03", "", 2),
  ("0302ff030302ff03", "02", "0302ff030302ff03", 0),
  ("0302ff030302ff03", "ff", "0302ff030302ff03", 0),
  -- Stripping the push-three-bytes prefix leaves `02ff03`, a two-byte push.
  ("0302ff030302ff03", "03", "02ff0302ff03", 2),
  ("02feed5169", "feed51", "02feed5169", 0),
  ("02feed5169", "02feed51", "69", 1),
  ("516902feed5169", "feed51", "516902feed5169", 0),
  ("516902feed5169", "02feed51", "516969", 1),
  -- Single pass: deleting `OP_0 OP_1` does not rescan what it uncovers.
  ("00005151", "0051", "0051", 1),
  ("000051005151", "0051", "0051", 2),
  -- A script ending in an invalid push can still lose that push.
  ("0003feed", "03feed", "00", 1),
  ("0003feed", "00", "03feed", 1)]

/-- Whether a case agrees: the resulting script, and the deletion count
recovered from the removed bytes. -/
def findAndDeleteAgrees (c : FindAndDeleteCase) : Bool :=
  let (script, pattern, expected, count) := c
  let s := hex script
  let d := hex pattern
  let result := findAndDelete s d
  let deletions := if d.isEmpty then 0 else (s.length - result.length) / d.length
  result == hex expected && deletions == count

#guard findAndDeleteCases.length == 16
#guard findAndDeleteCases.all findAndDeleteAgrees

/-! ## `script_p2sh_tests`: `norecurse`, `switchover`, `is` -/

/-- `VerifyScript` as `script_p2sh_tests.cpp`'s `Verify` calls it: no witness,
flags `P2SH` when strict and none otherwise, over Core's crediting and
spending transactions (no signature is checked by these cases). -/
def verifyP2sh (strict : Bool) (scriptSig scriptPubKey : List UInt8) : String :=
  match creditingTx scriptPubKey 0 with
  | none => "TEST_ERROR"
  | some credit =>
    match spendingTx credit scriptSig [] 0 with
    | none => "TEST_ERROR"
    | some spend =>
      let flags := verifyFlagsOf (if strict then ["P2SH"] else [])
      resultName (verifyScriptWith flags.policy flags.consensus
        ⟨credit.body.outputs.val, 0, spend⟩ scriptSig scriptPubKey [])

/-- `GetScriptForDestination(ScriptHash(script))`. -/
def payToScriptHash (script : List UInt8) : List UInt8 :=
  [0xa9, 0x14] ++ Hash160.hash160 script ++ [0x87]

/-- `invalidAsScript`: `OP_INVALIDOPCODE OP_INVALIDOPCODE`. -/
def invalidAsScript : List UInt8 := [0xff, 0xff]

/-- `norecurse`, first half: the outer script-hash check runs the redeem
script, which fails on the invalid opcode. -/
def norecurseOuter : String :=
  verifyP2sh true (pushEncoding invalidAsScript) (payToScriptHash invalidAsScript)

/-- `norecurse`, second half: only the outer script hash runs its redeem
script; the inner `HASH160 <hash> EQUAL` is evaluated as a plain script that
checks the hash. -/
def norecurseInner : String :=
  let p2sh := payToScriptHash invalidAsScript
  verifyP2sh true (pushEncoding invalidAsScript ++ pushEncoding p2sh) (payToScriptHash p2sh)

#guard norecurseOuter == "BAD_OPCODE"
#guard norecurseInner == "OK"

/-- `switchover`'s redeem script, `OP_11 OP_12 OP_EQUALVERIFY`. -/
def notValid : List UInt8 := [0x5b, 0x5c, 0x88]

#guard verifyP2sh false (pushEncoding notValid) (payToScriptHash notValid) == "OK"
#guard verifyP2sh true (pushEncoding notValid) (payToScriptHash notValid) == "EQUALVERIFY"

/-- `is`: a script-hash script is exactly `OP_HASH160`, a direct push of 20
bytes and `OP_EQUAL`. The nine assertions, each with its expected answer. -/
def isP2shCases : List (List UInt8 × Bool) :=
  let twenty := List.replicate 20 (0 : UInt8)
  [([0xa9] ++ pushEncoding twenty ++ [0x87], true),
   ([0xa9, 20] ++ twenty ++ [0x87], true),
   ([0xa9, 0x4c, 20] ++ twenty ++ [0x87], false),
   ([0xa9, 0x4d, 20, 0] ++ twenty ++ [0x87], false),
   ([0xa9, 0x4e, 20, 0, 0, 0] ++ twenty ++ [0x87], false),
   ([], false),
   ([0xa9] ++ pushEncoding twenty ++ pushEncoding twenty ++ [0x87], false),
   ([0x61] ++ pushEncoding twenty ++ [0x87], false),
   ([0xa9] ++ pushEncoding twenty ++ [0xac], false)]

#guard isP2shCases.length == 9
#guard isP2shCases.all fun (script, expected) => BtcLean.Script.isPayToScriptHash script == expected

/-! ## `script_tests`: `script_PushData`, `script_cltv_truncated`,
`script_IsPushOnly_on_invalid_scripts`, `compute_tapbranch`, `compute_tapleaf` -/

/-- `EvalScript` of a script on an empty stack under the flags, with a checker
that accepts no signature (`BaseSignatureChecker`): the final stack or Core's
error name. -/
def evalOnEmpty (flagNames : List String) (script : List UInt8) :
    Except String (List (List UInt8)) :=
  match eval (toFlags flagNames) .base .rejectAll 0 script [] with
  | .ok stack => .ok stack
  | .error e => .error (coreErrorName e)

/-- The stack `OP_PUSHDATA` forms leave: the one byte `0x5a`. -/
def pushedStack : List (List UInt8) := [[0x5a]]

/-- `script_PushData`: the direct push and the three `OP_PUSHDATA` forms of
one byte leave the same stack, and each truncated form fails with
`BAD_OPCODE`. The seven scripts of the test. -/
def pushDataAgrees : Bool :=
  evalOnEmpty ["P2SH"] [1, 0x5a] == .ok pushedStack &&
  evalOnEmpty ["P2SH"] [0x4c, 1, 0x5a] == .ok pushedStack &&
  evalOnEmpty ["P2SH"] [0x4d, 1, 0, 0x5a] == .ok pushedStack &&
  evalOnEmpty ["P2SH"] [0x4e, 1, 0, 0, 0, 0x5a] == .ok pushedStack &&
  evalOnEmpty ["P2SH"] [0x4c, 1] == .error "BAD_OPCODE" &&
  evalOnEmpty ["P2SH"] [0x4d, 1, 0] == .error "BAD_OPCODE" &&
  evalOnEmpty ["P2SH"] [0x4e, 1, 0, 0, 0] == .error "BAD_OPCODE"

#guard pushDataAgrees

-- `script_cltv_truncated`: `OP_CHECKLOCKTIMEVERIFY` alone, with the flag on,
-- fails with `INVALID_STACK_OPERATION`.
#guard evalOnEmpty ["CHECKLOCKTIMEVERIFY"] [0xb1] == .error "INVALID_STACK_OPERATION"

-- `script_IsPushOnly_on_invalid_scripts`: a truncated push is not push-only.
#guard BtcLean.Script.isPushOnly [1] == false

/-- The internal byte order of a hash written as Core's display hexadecimal
(`uint256{"..."}` reads the string as the byte-reversed value). -/
def displayHash (s : String) : List UInt8 := (hex s).reverse

-- `compute_tapbranch`: the branch hash of the two given hashes.
#guard Taproot.tapBranchHash
    (displayHash "8ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7")
    (displayHash "f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a") ==
  displayHash "a64c5b7b943315f9b805d7a7296bedfcfd08919270a1f7a1466e98f8693d8cd9"

/-- The script `foobar` of `compute_tapleaf`. -/
def foobar : List UInt8 := "foobar".toUTF8.toList

-- `compute_tapleaf`: the leaf hashes of `foobar` under leaf versions `0xc0`
-- and `0xc2`.
#guard Taproot.tapLeafHash 0xc0 foobar ==
  displayHash "edbc10c272a1215dcdcc11d605b9027b5ad6ed97cd45521203f136767b5b9c06"
#guard Taproot.tapLeafHash 0xc2 foobar ==
  displayHash "8b5c4f90ae6bf76e259dbef5d8a59df06359c391b59263741b25eca76451b27a"

/-! ## `script_standard_push` -/

/-- `CScript() << i` for a non-negative integer: `OP_0`, `OP_1` to `OP_16`, or
a canonical push of the script number's bytes. -/
def pushInt (i : Nat) : List UInt8 :=
  if i = 0 then [0x00]
  else if i ≤ 16 then [UInt8.ofNat (0x50 + i)]
  else pushEncoding (Script.ScriptNum.encode (Int.ofNat i))

/-- The spend of `script_standard_push`: the scriptSig alone, against
`OP_1`, under `MINIMALDATA` and a checker that accepts no signature. -/
def standardPushVerdict (scriptSig : List UInt8) : Option String :=
  match creditingTx [0x51] 0 with
  | none => none
  | some credit =>
    match spendingTx credit scriptSig [] 0 with
    | none => none
    | some spend =>
      let flags := verifyFlagsOf ["MINIMALDATA"]
      some (resultName (verifyScriptWith flags.policy flags.consensus
        ⟨credit.body.outputs.val, 0, spend⟩ scriptSig [0x51] []))

/-- Whether one scriptSig is push-only and verifies against `OP_1` with
`MINIMALDATA`. -/
def standardPushOk (scriptSig : List UInt8) : Bool :=
  BtcLean.Script.isPushOnly scriptSig && standardPushVerdict scriptSig == some "OK"

/-- The number of integers `script_standard_push` pushes (`0 ≤ i < 67000`). -/
def standardPushIntegers : Nat := 67000

/-- The number of data pushes (`0 ≤ length ≤ MAX_SCRIPT_ELEMENT_SIZE = 520`;
the data bytes are `'\111'`, that is `0x49`). -/
def standardPushLengths : Nat := 521

-- Core's two loops push 67,000 integers and 521 data lengths: 67,521 in all.
#guard standardPushIntegers + standardPushLengths == 67521

/-- Run `script_standard_push`: how many pushes ran and how many failed. -/
def runStandardPush : Nat × Nat :=
  let ints := (List.range standardPushIntegers).filter fun i => !standardPushOk (pushInt i)
  let datas := (List.range standardPushLengths).filter fun n =>
    !standardPushOk (pushEncoding (List.replicate n 0x49))
  (standardPushIntegers + standardPushLengths, ints.length + datas.length)

/-! ## The key-dependent cases, on derived vectors -/

/-- One generated row: name, spent scriptPubKey, spending transaction, spent
amount, flags, expected result. -/
abbrev SignedRow := String × String × String × Nat × String × String

/-- The rows, parsed. -/
def signedRows : List SignedRow :=
  (fields Vectors.rawEntries '\n').filterMap fun line =>
    match fields line '\t' with
    | [name, spk, tx, amount, flags, expected] =>
      some (name, spk, tx, amount.toNat!, flags, expected)
    | _ => none

/-- The result a row's verification gives, or a test error. -/
def runSigned (row : SignedRow) : String :=
  let (_, spkHex, txHex, amount, flagField, _) := row
  let spk := hex spkHex
  match decodeTxExact (hex txHex), decodeTxOutExact (le 8 amount ++ prefixed spk) with
  | some tx, some out =>
    match tx.body.inputs.val[0]? with
    | none => "TEST_ERROR: no input"
    | some input =>
      let flags := verifyFlagsOf (flagNames flagField)
      resultName (verifyScriptWith flags.policy flags.consensus ⟨[out], 0, tx⟩
        input.scriptSig.code.val spk (tx.inputWitness 0))
  | _, _ => "TEST_ERROR: does not decode"

/-- Whether a row's result is the expected one. `FAIL` means any error: Core
asserts only that verification is false. -/
def signedAgrees (row : SignedRow) : Bool :=
  let got := runSigned row
  if row.2.2.2.2.2 == "FAIL" then got != "OK" && !got.startsWith "TEST_ERROR"
  else got == row.2.2.2.2.2

/-- The rows whose result differs from the expected one. -/
def signedFailures : List String := (signedRows.filter fun r => !signedAgrees r).map (·.1)

#guard signedRows.length == Vectors.rowCount
#guard Vectors.rowCount == 107
#guard signedFailures == []

/-- Rows of one test case, by name prefix. -/
def signedCount (prefix_ : String) : Nat :=
  (signedRows.filter fun r => r.1.startsWith prefix_).length

#guard signedCount "p2sh sign" == 64
#guard signedCount "multisig_verify" == 30
#guard signedCount "script_CHECKMULTISIG12" == 4
#guard signedCount "script_CHECKMULTISIG23" == 9

/-! ## The `lake test` entry -/

/-- Run `script_standard_push`; `true` when no push fails to verify. -/
def check : IO Bool := do
  let (ran, failed) := runStandardPush
  IO.println s!"script_standard_push (v28.0): {ran} pushes, {ran - failed} verify"
  return failed == 0

end Tests.CoreCpp
