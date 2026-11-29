import BtcVerified.Script.Interpreter
import BtcVerified.Script.OpSuccess
import BtcVerified.Script.Taproot
import BtcVerified.Script.Spend.Checker

/-!
  # Witness programs: `VerifyWitnessProgram`

  Bitcoin Core's witness spend modes (`src/script/interpreter.cpp:1787-1956`,
  v28.0), consensus flags only. The witness is given in wire order (bottom
  element first); the interpreter's stacks are top first, so the remaining
  witness elements are reversed before execution.

  * `witnessProgram?` is `CScript::IsWitnessProgram` (`script.cpp`): 4 to 42
    bytes, a version opcode `OP_0` or `OP_1..OP_16`, then one direct push of
    the rest.
  * `executeWitnessScript` is `ExecuteWitnessScript` (`:1787-1825`). In
    tapscript the `OpSuccessScan` pre-scan comes first and overrides
    everything: a reached `OP_SUCCESSx` succeeds at once, a truncated push
    before one fails (`BAD_OPCODE`); then the initial stack may hold at most
    1,000 elements. In both witness versions no initial element may exceed
    520 bytes. The script then runs, and must leave exactly one element,
    which must be true (implicit clean stack).
  * `verifyWitnessProgram` is `VerifyWitnessProgram` (`:1868-1956`):
    - version 0, 32 bytes (P2WSH): the last witness element is the script,
      its single SHA-256 must be the program, and it runs under
      `SigVersion.witnessV0` on the other elements;
    - version 0, 20 bytes (P2WPKH): the witness must have exactly two
      elements, which run under `OP_DUP OP_HASH160 <program> OP_EQUALVERIFY
      OP_CHECKSIG`;
    - version 0, any other length: `WITNESS_PROGRAM_WRONG_LENGTH`;
    - version 1, 32 bytes, not P2SH-wrapped (Taproot): succeeds when the
      TAPROOT flag is off; otherwise `verifyTaproot`;
    - every other version, length or wrapping succeeds (upgrade path; the
      DISCOURAGE flag and the pay-to-anchor case only matter to policy).
  * `verifyTaproot` (`:1904-1946`): an empty witness fails; an annex (BIP341,
    `Taproot.annex?`) is removed and kept for signature hashing. One
    remaining element is a key-path signature, checked with
    `checkSchnorrSignature` under the program as key and no extension.
    Otherwise the top is the control block (its length is checked first,
    `TAPROOT_WRONG_CONTROL_SIZE`), the next is the leaf script, and
    `Taproot.verifyScriptPath` must accept the commitment
    (`WITNESS_PROGRAM_MISMATCH`). Leaf version `0xc0` runs as tapscript with
    the initial validation weight `witnessSerializedSize witness + 50`
    (BIP342: the serialized size of the whole witness, annex included); any
    other leaf version succeeds.

  Only the interpreter's `findAndDelete` and BIP66 handling are used (inside
  `eval`); nothing about signature encoding is decided here.
-/

namespace BtcVerified.Script

/-- `CScript::IsWitnessProgram`: the witness version and program of a
script of 4 to 42 bytes made of a version opcode (`OP_0` or `OP_1..OP_16`)
and one direct push of everything after it. -/
def witnessProgram? (script : List UInt8) : Option (Nat × List UInt8) :=
  match script with
  | op :: size :: program =>
    if 4 ≤ script.length ∧ script.length ≤ 42 ∧
        (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) ∧ size.toNat + 2 = script.length then
      some (if op = 0 then 0 else op.toNat - 0x50, program)
    else none
  | _ => none

/-- `CScript::IsPayToScriptHash`: exactly `OP_HASH160 <20 bytes> OP_EQUAL`. -/
def isPayToScriptHash (script : List UInt8) : Bool :=
  script.length == 23 && script[0]? == some 0xa9 && script[1]? == some 0x14 &&
    script[22]? == some 0x87

/-- `CScript::IsPushOnly`: every token reads and is a push or a small
number (opcode at most `OP_16`; `OP_RESERVED` counts as a push). -/
def isPushOnly (script : List UInt8) : Bool :=
  match script with
  | [] => true
  | op :: tail =>
    match _h : Token.read op tail with
    | none => false
    | some (_, rest) => decide (op.toNat ≤ 0x60) && isPushOnly rest
termination_by script.length
decreasing_by exact Token.read_progress _h

/-- `GetSerializeSize(witness.stack)`: the CompactSize element count, then
each element's CompactSize length and bytes. -/
def witnessSerializedSize (witness : List (List UInt8)) : Nat :=
  (CompactSize.encode (UInt64.ofNat witness.length)).length +
    (witness.map fun element =>
      (CompactSize.encode (UInt64.ofNat element.length)).length + element.length).sum

/-- The script a P2WPKH program runs: `OP_DUP OP_HASH160 <program>
OP_EQUALVERIFY OP_CHECKSIG`. -/
def payToWitnessKeyHashScript (program : List UInt8) : List UInt8 :=
  [0x76, 0xa9] ++ pushEncoding program ++ [0x88, 0xac]

/-- `ExecuteWitnessScript`: the tapscript pre-scan and initial stack limit,
the 520-byte limit on initial elements, then the script, which must leave
exactly one true element. The stack is top first. -/
def executeWitnessScript (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    Except SpendError Unit :=
  if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .found then .ok ()
  else if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .malformed then
    .error (.script .badOpcode)
  else if sigVersion = .tapscript ∧ 1000 < stack.length then .error (.script .stackSize)
  else if stack.any (fun element => 520 < element.length) then .error (.script .pushSize)
  else
    match eval flags sigVersion checker validationWeight script stack with
    | .error e => .error (.script e)
    | .ok [top] => if castToBool top then .ok () else .error .evalFalse
    | .ok _ => .error .cleanStack

/-- The BIP341 leaf version of tapscript. -/
def tapscriptLeafVersion : UInt8 := 0xc0

/-- The tapleaf hash of a leaf script under a leaf version, as a 32-byte
hash. -/
def tapleafHash (leafVersion : UInt8) (script : List UInt8) : Hash256 :=
  ⟨Taproot.tapLeafHash leafVersion script, Taproot.tapLeafHash_length _ _⟩

/-- A Taproot spend of the 32-byte program (output key), with the TAPROOT
flag on: annex removal, then the key path or the script path. -/
def verifyTaproot (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (program : List UInt8) : Except SpendError Unit :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => .error .witnessProgramWitnessEmpty
  | [sig] => ctx.checkSchnorrSignature annex none sig program
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | none => .error .taprootWrongControlSize
    | some cb =>
      if !Taproot.verifyScriptPath program control script then .error .witnessProgramMismatch
      else if cb.leafVersion = tapscriptLeafVersion then
        executeWitnessScript flags .tapscript
          (ctx.signatureChecker annex (some (tapleafHash cb.leafVersion script)))
          (witnessSerializedSize witness + 50) script inputs
      else .ok ()

/-- `VerifyWitnessProgram` for a witness (bottom element first), witness
version and program; `isP2sh` says whether the program was a P2SH redeem
script. -/
def verifyWitnessProgram (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (version : Nat) (program : List UInt8) (isP2sh : Bool) : Except SpendError Unit :=
  if version = 0 then
    if program.length = 32 then
      match witness.getLast? with
      | none => .error .witnessProgramWitnessEmpty
      | some script =>
        if Sha256.sha256 script = program then
          executeWitnessScript flags .witnessV0 (ctx.signatureChecker none none) 0 script
            witness.dropLast.reverse
        else .error .witnessProgramMismatch
    else if program.length = 20 then
      if witness.length = 2 then
        executeWitnessScript flags .witnessV0 (ctx.signatureChecker none none) 0
          (payToWitnessKeyHashScript program) witness.reverse
      else .error .witnessProgramMismatch
    else .error .witnessProgramWrongLength
  else if version = 1 ∧ program.length = 32 ∧ isP2sh = false then
    if flags.taproot then verifyTaproot flags ctx witness program else .ok ()
  else .ok ()

end BtcVerified.Script
