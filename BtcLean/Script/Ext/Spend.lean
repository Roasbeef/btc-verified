import BtcLean.Script.Spend.VerifyScript
import BtcLean.Script.Ext.Step
import BtcLean.Script.Ext.Scan

/-!
  # Extended spend verification

  The consensus spend rule (`Spend.WitnessProgram`, `Spend.VerifyScript`)
  with tapscript leaves run by the extended interpreter. Every function
  returns the current input's `OP_CHECKCONTRACTVERIFY` log on success, for
  the transaction-level judgment (`Ext.TxCheck`).

  * `xExecuteWitnessScript` is `executeWitnessScript` with the extended
    pre-scan (`xscan`: enabled bytes are no longer `OP_SUCCESSx`) and the
    extended run; a run halted by an opcode succeeds with the log so far,
    without the clean-stack check.
  * `xVerifyTaproot` is `verifyTaproot`, passing to the script the input's
    view (`TxView.ofSpend`) with the control block's internal key and the
    Merkle root it proves (`ControlBlock.merkleRoot`).
  * `xVerifyWitnessProgram` and `xVerifyScript` are `verifyWitnessProgram`
    and `verifyScript` with the Taproot branch replaced. Every other branch
    runs the consensus functions and yields an empty log; a P2SH-wrapped
    witness program is never Taproot.

  `Ext.Properties` proves that with the empty table each is the consensus
  function with an empty log.
-/

namespace BtcLean.Script.Ext

open BtcLean.Script.Interpreter

/-- A consensus verdict as an extended verdict with an empty log. -/
def liftSpend (r : Except SpendError Unit) : Except ExtError (List CcvEvent) :=
  match r with
  | .ok () => .ok []
  | .error e => .error (.spend e)

/-- `ExecuteWitnessScript` under the extended interpreter, returning the
`OP_CHECKCONTRACTVERIFY` log. -/
def xExecuteWitnessScript (ops : ExtOpcodes) (v : TxView) (flags : Flags)
    (sigVersion : SigVersion) (checker : SignatureChecker) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8)) : Except ExtError (List CcvEvent) :=
  if sigVersion = .tapscript ∧ xscan ops script = .found then .ok []
  else if sigVersion = .tapscript ∧ xscan ops script = .malformed then
    .error (scriptError .badOpcode)
  else if sigVersion = .tapscript ∧ 1000 < stack.length then .error (scriptError .stackSize)
  else if stack.any (fun element => 520 < element.length) then .error (scriptError .pushSize)
  else
    match xevalState ops v flags sigVersion checker validationWeight script stack with
    | .error e => .error e
    | .ok s =>
      if s.halted then .ok s.log
      else match s.core.stack with
        | [top] => if castToBool top then .ok s.log else .error (.spend .evalFalse)
        | _ => .error (.spend .cleanStack)

/-- A Taproot spend under the extended interpreter: `verifyTaproot`, with
the control block's internal key and the proven Merkle root passed to the
leaf script. -/
def xVerifyTaproot (ops : ExtOpcodes) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) : Except ExtError (List CcvEvent) :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => .error (.spend .witnessProgramWitnessEmpty)
  | [sig] => liftSpend (ctx.checkSchnorrSignature annex Option.none sig program)
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | Option.none => .error (.spend .taprootWrongControlSize)
    | some cb =>
      if !Taproot.verifyScriptPath program control script then
        .error (.spend .witnessProgramMismatch)
      else if cb.leafVersion = tapscriptLeafVersion then
        xExecuteWitnessScript ops (TxView.ofSpend ctx cb.internalKey (cb.merkleRoot script))
          flags .tapscript
          (ctx.signatureChecker annex (some (tapleafHash cb.leafVersion script)))
          (witnessSerializedSize witness + 50) script inputs
      else .ok []

/-- `VerifyWitnessProgram` with Taproot spends under the extended
interpreter. -/
def xVerifyWitnessProgram (ops : ExtOpcodes) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    Except ExtError (List CcvEvent) :=
  if version = 1 ∧ program.length = 32 ∧ isP2sh = false ∧ flags.taproot then
    xVerifyTaproot ops flags ctx witness program
  else liftSpend (verifyWitnessProgram flags ctx witness version program isP2sh)

/-- `VerifyScript` for one input with Taproot spends under the extended
interpreter, returning the input's `OP_CHECKCONTRACTVERIFY` log. -/
def xVerifyScript (ops : ExtOpcodes) (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    Except ExtError (List CcvEvent) :=
  match verifyLegacyStacks flags (ctx.signatureChecker Option.none Option.none) scriptSig
      scriptPubKey with
  | .error e => .error (.spend e)
  | .ok stack =>
    let bare : Except ExtError (Bool × List CcvEvent) :=
      match flags.witness, witnessProgram? scriptPubKey with
      | true, some (version, program) =>
        if scriptSig ≠ [] then .error (.spend .witnessMalleated)
        else (xVerifyWitnessProgram ops flags ctx witness version program false).map
          fun log => (true, log)
      | _, _ => .ok (false, [])
    match bare with
    | .error e => .error e
    | .ok (bareWitness, log) =>
      let p2sh :=
        if flags.p2sh && isPayToScriptHash scriptPubKey then
          verifyPayToScriptHash flags ctx scriptSig witness stack
        else .ok false
      match p2sh with
      | .error e => .error (.spend e)
      | .ok p2shWitness =>
        if flags.witness && !(bareWitness || p2shWitness) && !witness.isEmpty then
          .error (.spend .witnessUnexpected)
        else .ok log

end BtcLean.Script.Ext
