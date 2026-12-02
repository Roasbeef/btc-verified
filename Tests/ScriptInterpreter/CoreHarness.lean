import BtcLean.Script.Interpreter
import Tests.ScriptInterpreter.Assembler
import Tests.ScriptInterpreter.CoreVectors

/-!
  # Running Bitcoin Core's `script_tests.json` on the legacy path

  A minimal test-side `VerifyScript` for the plain legacy spend
  (`src/script/interpreter.cpp:1958-1986`, v28.0): evaluate the scriptSig on
  an empty stack, then the scriptPubKey on the resulting stack, both under
  `SigVersion.base`, and require a non-empty final stack whose top is true.
  The signature checker rejects everything.

  This harness runs the consensus interpreter `eval` only; every row also
  runs, under its full flag set, through the spend rule in
  `Tests/ScriptSpend`. An entry is selected here when every one of its
  flags is

  * a consensus flag `eval` takes (`P2SH`, `DERSIG`, `NULLDUMMY`,
    `CHECKLOCKTIMEVERIFY`, `CHECKSEQUENCEVERIFY`, `WITNESS`, `TAPROOT`), or
  * unobservable on the selected entries: `STRICTENC`, `LOW_S` and
    `NULLFAIL` only act inside signature opcodes (`interpreter.cpp:200-226,
    340, 1185`), and `MINIMALIF` only in witness v0 (`:620-626`);

  and, further, neither script contains a signature opcode (`OP_CHECKSIG`,
  `OP_CHECKSIGVERIFY`, `OP_CHECKMULTISIG`, `OP_CHECKMULTISIGVERIFY`,
  `OP_CHECKSIGADD`) among its tokens, the scriptPubKey is not a P2SH script
  when `P2SH` is set (`:2008`), and it is not a witness program when
  `WITNESS` is set (`:1991-1992`). Under those conditions Core's
  `VerifyScript` reduces to the legacy path above.

  The rejecting checker is exact for the selected entries: they contain no
  signature opcode, and Core's test transaction has `nLockTime = 0` and
  `nSequence = 0xffffffff`, for which `CheckLockTime` and `CheckSequence`
  return false on every operand they are asked about (`:1701-1783`).
-/

namespace Tests.ScriptInterpreter

open BtcLean.Script

/-- Core's name for each interpreter error (`script_error.cpp`). -/
def coreErrorName : ScriptError → String
  | .scriptSize => "SCRIPT_SIZE"
  | .pushSize => "PUSH_SIZE"
  | .opCount => "OP_COUNT"
  | .stackSize => "STACK_SIZE"
  | .badOpcode => "BAD_OPCODE"
  | .disabledOpcode => "DISABLED_OPCODE"
  | .invalidStackOperation => "INVALID_STACK_OPERATION"
  | .invalidAltstackOperation => "INVALID_ALTSTACK_OPERATION"
  | .unbalancedConditional => "UNBALANCED_CONDITIONAL"
  | .opReturn => "OP_RETURN"
  | .verify => "VERIFY"
  | .equalVerify => "EQUALVERIFY"
  | .numEqualVerify => "NUMEQUALVERIFY"
  | .checkSigVerify => "CHECKSIGVERIFY"
  | .checkMultiSigVerify => "CHECKMULTISIGVERIFY"
  | .invalidNumber => "UNKNOWN_ERROR"
  | .negativeLockTime => "NEGATIVE_LOCKTIME"
  | .unsatisfiedLockTime => "UNSATISFIED_LOCKTIME"
  | .pubkeyCount => "PUBKEY_COUNT"
  | .sigCount => "SIG_COUNT"
  | .sigDer => "SIG_DER"
  | .sigNullDummy => "SIG_NULLDUMMY"
  | .pubkeyType => "PUBKEYTYPE"
  | .schnorrSigSize => "SCHNORR_SIG_SIZE"
  | .schnorrSigHashType => "SCHNORR_SIG_HASHTYPE"
  | .schnorrSig => "SCHNORR_SIG"
  | .tapscriptValidationWeight => "TAPSCRIPT_VALIDATION_WEIGHT"
  | .tapscriptMinimalIf => "TAPSCRIPT_MINIMALIF"
  | .tapscriptCheckMultiSig => "TAPSCRIPT_CHECKMULTISIG"
  | .minimalData => "MINIMALDATA"
  | .discourageUpgradableNops => "DISCOURAGE_UPGRADABLE_NOPS"
  | .minimalIf => "MINIMALIF"
  | .sigHighS => "SIG_HIGH_S"
  | .sigHashType => "SIG_HASHTYPE"
  | .witnessPubkeyType => "WITNESS_PUBKEYTYPE"
  | .sigNullFail => "NULLFAIL"
  | .opCodeSeparator => "OP_CODESEPARATOR"
  | .sigFindAndDelete => "SIG_FINDANDDELETE"
  | .discourageUpgradablePubkeyType => "DISCOURAGE_UPGRADABLE_PUBKEYTYPE"

/-- The test-side legacy `VerifyScript`: Core's error name, or `OK`. -/
def verifyLegacy (flags : Flags) (scriptSig scriptPubKey : List UInt8) : String :=
  match eval flags .base .rejectAll 0 scriptSig [] with
  | .error e => coreErrorName e
  | .ok stack =>
    match eval flags .base .rejectAll 0 scriptPubKey stack with
    | .error e => coreErrorName e
    | .ok (top :: _) => if castToBool top then "OK" else "EVAL_FALSE"
    | .ok [] => "EVAL_FALSE"

/-- The consensus flags this interpreter models. -/
def modelledFlags : List String :=
  ["P2SH", "DERSIG", "NULLDUMMY", "CHECKLOCKTIMEVERIFY", "CHECKSEQUENCEVERIFY", "WITNESS",
    "TAPROOT"]

/-- Policy flags that cannot act on a legacy spend without signature opcodes. -/
def unobservableFlags : List String := ["STRICTENC", "LOW_S", "NULLFAIL", "MINIMALIF"]

/-- The flags of a comma-separated flag list. -/
def toFlags (names : List String) : Flags :=
  ⟨names.contains "P2SH", names.contains "DERSIG", names.contains "NULLDUMMY",
    names.contains "CHECKLOCKTIMEVERIFY", names.contains "CHECKSEQUENCEVERIFY",
    names.contains "WITNESS", names.contains "TAPROOT"⟩

/-- The opcodes of a script's tokens, up to the first truncated push. -/
def tokenOpcodes (bytes : List UInt8) : List UInt8 :=
  match bytes with
  | [] => []
  | op :: tail =>
    match _h : Token.read op tail with
    | none => []
    | some (_, rest) => op :: tokenOpcodes rest
termination_by bytes.length
decreasing_by exact Token.read_progress _h

/-- Whether a script has a signature opcode among its tokens. -/
def hasSignatureOpcode (bytes : List UInt8) : Bool :=
  (tokenOpcodes bytes).any fun op => [0xac, 0xad, 0xae, 0xaf, 0xba].contains op

/-- `CScript::IsPayToScriptHash`: `OP_HASH160 <20 bytes> OP_EQUAL`. -/
def isPayToScriptHash (bytes : List UInt8) : Bool :=
  bytes.length == 23 && bytes[0]? == some 0xa9 && bytes[1]? == some 0x14 &&
    bytes[22]? == some 0x87

/-- `CScript::IsWitnessProgram`: a version opcode and one direct push of 2 to
40 bytes, 4 to 42 bytes in all. -/
def isWitnessProgram (bytes : List UInt8) : Bool :=
  match bytes with
  | version :: size :: _ =>
    4 ≤ bytes.length && bytes.length ≤ 42 &&
      (version == 0 || (0x51 ≤ version && version ≤ 0x60)) && size.toNat + 2 == bytes.length
  | _ => false

/-- One witness-free row of `script_tests.json`. -/
abbrev CoreEntry := Nat × String × String × String × String

/-- The rows, parsed from their tab-separated form. -/
def coreEntries : List CoreEntry :=
  (CoreVectors.rawEntries.split (· == '\n')).toList.filterMap fun line =>
    match (line.toString.split (· == '\t')).toList.map (·.toString) with
    | [index, scriptSig, scriptPubKey, flags, expected] =>
      some (index.toNat!, scriptSig, scriptPubKey, flags, expected)
    | _ => none

/-- Why a row is not run, or `none` if it is selected. -/
def exclusion (entry : CoreEntry) : Option String :=
  let (_, sigText, pubKeyText, flagText, _) := entry
  let flags := (flagText.split (· == ',')).toList.map (·.toString) |>.filter (· ≠ "")
  match assemble sigText, assemble pubKeyText with
  | some sig, some pubKey =>
    if !flags.all (fun f => modelledFlags.contains f || unobservableFlags.contains f) then
      some "unmodelled policy flag"
    else if hasSignatureOpcode sig || hasSignatureOpcode pubKey then some "signature opcode"
    else if flags.contains "P2SH" && isPayToScriptHash pubKey then some "P2SH spend"
    else if flags.contains "WITNESS" && isWitnessProgram pubKey then some "witness program"
    else none
  | _, _ => some "does not assemble"

/-- The outcome of one selected row: its index, the expected error, and the
error the legacy path produces. -/
def runEntry (entry : CoreEntry) : Nat × String × String :=
  let (index, sigText, pubKeyText, flagText, expected) := entry
  let flags := (flagText.split (· == ',')).toList.map (·.toString)
  let sig := (assemble sigText).getD []
  let pubKey := (assemble pubKeyText).getD []
  (index, expected, verifyLegacy (toFlags flags) sig pubKey)

/-- The selected rows. -/
def selectedEntries : List CoreEntry := coreEntries.filter fun e => (exclusion e).isNone

/-- The outcomes of the selected rows. -/
def outcomes : List (Nat × String × String) := selectedEntries.map runEntry

/-- Selected rows whose verdict (OK versus failure) differs from Core's. -/
def verdictMismatches : List (Nat × String × String) :=
  outcomes.filter fun (_, expected, got) => (expected == "OK") != (got == "OK")

/-- Selected rows with the right verdict but a different error name. -/
def errorMismatches : List (Nat × String × String) :=
  outcomes.filter fun (_, expected, got) =>
    (expected == "OK") == (got == "OK") && expected != got

/-- How many rows each exclusion reason removes. -/
def exclusionCounts : List (String × Nat) :=
  ["unmodelled policy flag", "signature opcode", "P2SH spend", "witness program",
    "does not assemble"].map fun reason =>
    (reason, (coreEntries.filter fun e => exclusion e == some reason).length)

end Tests.ScriptInterpreter
