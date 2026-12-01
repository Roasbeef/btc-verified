import BtcLean.Script.Interpreter.PolicyEval
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Witness programs under the policy flags

  `VerifyWitnessProgram` and `ExecuteWitnessScript` of Bitcoin Core v28.0
  (`src/script/interpreter.cpp:1788-1956`) with the policy flags, on top of
  the consensus definitions of `WitnessProgram`:

  * every script runs under `evalWith p` (so the interpreter's policy rules
    apply inside witness scripts and tapscripts);
  * DISCOURAGE_OP_SUCCESS: a tapscript whose pre-scan reaches an
    `OP_SUCCESSx` fails instead of succeeding (`:1802-1806`);
  * DISCOURAGE_UPGRADABLE_TAPROOT_VERSION: a script path with a leaf version
    other than `0xc0` fails instead of succeeding (`:1941-1943`);
  * DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM: every witness program of an
    unknown version, length or wrapping fails instead of succeeding, except
    the pay-to-anchor program `OP_1 <0x4e73>` outside P2SH, which succeeds
    whatever the flags (`:1946-1953`; `CScript::IsPayToAnchor`,
    `src/script/script.cpp:216-222`).

  With `PolicyFlags.none` each function is its consensus counterpart;
  `PolicyProperties` proves it.
-/

namespace BtcLean.Script

/-- `CScript::IsPayToAnchor(version, program)`: version 1 and the two-byte
program `4e 73`. -/
def isPayToAnchor (version : Nat) (program : List UInt8) : Bool :=
  version == 1 && program == [0x4e, 0x73]

/-- `ExecuteWitnessScript` under the policy flags. -/
def executeWitnessScriptWith (p : PolicyFlags) (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) : Except SpendError Unit :=
  if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .found then
    if p.discourageOpSuccess then .error .discourageOpSuccess else .ok ()
  else if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .malformed then
    .error (.script .badOpcode)
  else if sigVersion = .tapscript ∧ 1000 < stack.length then .error (.script .stackSize)
  else if stack.any (fun element => 520 < element.length) then .error (.script .pushSize)
  else
    match evalWith p flags sigVersion checker validationWeight script stack with
    | .error e => .error (.script e)
    | .ok [top] => if castToBool top then .ok () else .error .evalFalse
    | .ok _ => .error .cleanStack

/-- A Taproot spend under the policy flags (TAPROOT on). -/
def verifyTaprootWith (p : PolicyFlags) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) : Except SpendError Unit :=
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
        executeWitnessScriptWith p flags .tapscript
          (ctx.signatureChecker annex (some (tapleafHash cb.leafVersion script)))
          (witnessSerializedSize witness + 50) script inputs
      else if p.discourageUpgradableTaprootVersion then .error .discourageUpgradableTaprootVersion
      else .ok ()

/-- `VerifyWitnessProgram` under the policy flags. -/
def verifyWitnessProgramWith (p : PolicyFlags) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    Except SpendError Unit :=
  if version = 0 then
    if program.length = 32 then
      match witness.getLast? with
      | none => .error .witnessProgramWitnessEmpty
      | some script =>
        if Sha256.sha256 script = program then
          executeWitnessScriptWith p flags .witnessV0 (ctx.signatureChecker none none) 0 script
            witness.dropLast.reverse
        else .error .witnessProgramMismatch
    else if program.length = 20 then
      if witness.length = 2 then
        executeWitnessScriptWith p flags .witnessV0 (ctx.signatureChecker none none) 0
          (payToWitnessKeyHashScript program) witness.reverse
      else .error .witnessProgramMismatch
    else .error .witnessProgramWrongLength
  else if version = 1 ∧ program.length = 32 ∧ isP2sh = false then
    if flags.taproot then verifyTaprootWith p flags ctx witness program else .ok ()
  else if p.discourageUpgradableWitnessProgram && !(!isP2sh && isPayToAnchor version program) then
    .error .discourageUpgradableWitnessProgram
  else .ok ()

end BtcLean.Script
