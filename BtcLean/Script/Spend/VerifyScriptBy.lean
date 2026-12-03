import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Spend.SpendChecker

/-!
  # The spend rule over any answers to its checks

  `verifyScript` and `scriptCheck` take a `SpendContext` and compute every
  signature, lock-time and sequence answer from it: through
  `SpendContext.signatureChecker` for each script run (one checker with no
  annex or tapleaf hash for legacy, P2SH and witness v0 scripts, one per
  tapscript leaf) and through `SpendContext.checkSchnorrSignature` on the
  Taproot key path. The definitions here are the same rule with those
  answers taken from a `SpendChecker` instead, line for line:
  `verifyTaprootBy`, `verifyWitnessProgramBy`, `verifyPayToScriptHashBy`,
  `verifyScriptBy` and `scriptCheckBy`. Everything else the rule reads
  (the scripts, the witness, the flags, the Taproot commitment) is
  unchanged.

  The context-based definitions are the instance at the transaction's own
  answers, `SpendContext.spendChecker`, and the equations below hold by
  `rfl`: no existing definition changed.

  Checked claims:
  * `verifyTaproot_eq_verifyTaprootBy`,
    `verifyWitnessProgram_eq_verifyWitnessProgramBy`,
    `verifyPayToScriptHash_eq_verifyPayToScriptHashBy`,
    `verifyScript_eq_verifyScriptBy`: each context-based step is its
    `…By` form at the context's `spendChecker`.
  * `scriptCheck_eq_scriptCheckBy`: the script judgment for coins, index and
    transaction is `scriptCheckBy` at the `spendChecker` of the context they
    make.
-/

namespace BtcLean.Script

/-- A Taproot spend of the 32-byte program (output key) with the TAPROOT flag
on, with the Schnorr answers taken from a spend checker: annex removal, then
the key path or the script path. -/
def verifyTaprootBy (flags : Flags) (sc : SpendChecker) (witness : List (List UInt8))
    (program : List UInt8) : Except SpendError Unit :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => .error .witnessProgramWitnessEmpty
  | [sig] => sc.checkSchnorr annex none sig program
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | none => .error .taprootWrongControlSize
    | some cb =>
      if !Taproot.verifyScriptPath program control script then .error .witnessProgramMismatch
      else if cb.leafVersion = tapscriptLeafVersion then
        executeWitnessScript flags .tapscript
          (sc.signatureChecker annex (some (tapleafHash cb.leafVersion script)))
          (witnessSerializedSize witness + 50) script inputs
      else .ok ()

/-- `VerifyWitnessProgram` with the checker answers taken from a spend
checker. -/
def verifyWitnessProgramBy (flags : Flags) (sc : SpendChecker) (witness : List (List UInt8))
    (version : Nat) (program : List UInt8) (isP2sh : Bool) : Except SpendError Unit :=
  if version = 0 then
    if program.length = 32 then
      match witness.getLast? with
      | none => .error .witnessProgramWitnessEmpty
      | some script =>
        if Sha256.sha256 script = program then
          executeWitnessScript flags .witnessV0 (sc.signatureChecker none none) 0 script
            witness.dropLast.reverse
        else .error .witnessProgramMismatch
    else if program.length = 20 then
      if witness.length = 2 then
        executeWitnessScript flags .witnessV0 (sc.signatureChecker none none) 0
          (payToWitnessKeyHashScript program) witness.reverse
      else .error .witnessProgramMismatch
    else .error .witnessProgramWrongLength
  else if version = 1 ∧ program.length = 32 ∧ isP2sh = false then
    if flags.taproot then verifyTaprootBy flags sc witness program else .ok ()
  else .ok ()

/-- The P2SH step of `VerifyScript` with the checker answers taken from a
spend checker. Returns whether a witness program was verified. -/
def verifyPayToScriptHashBy (flags : Flags) (sc : SpendChecker) (scriptSig : List UInt8)
    (witness : List (List UInt8)) (stack : List (List UInt8)) : Except SpendError Bool :=
  if !isPushOnly scriptSig then .error .sigPushOnly else
  match stack with
  | [] => .error .evalFalse
  | redeemScript :: rest =>
    match eval flags .base (sc.signatureChecker none none) 0 redeemScript rest with
    | .error e => .error (.script e)
    | .ok [] => .error .evalFalse
    | .ok (top :: _) =>
      if !castToBool top then .error .evalFalse else
      match flags.witness, witnessProgram? redeemScript with
      | true, some (version, program) =>
        if scriptSig ≠ pushEncoding redeemScript then .error .witnessMalleatedP2sh
        else (verifyWitnessProgramBy flags sc witness version program true).map fun _ => true
      | _, _ => .ok false

/-- `VerifyScript` for one input with the checker answers taken from a spend
checker. -/
def verifyScriptBy (flags : Flags) (sc : SpendChecker) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : Except SpendError Unit := do
  let stack ← verifyLegacyStacks flags (sc.signatureChecker none none) scriptSig scriptPubKey
  let bareWitness ← match flags.witness, witnessProgram? scriptPubKey with
    | true, some (version, program) =>
      if scriptSig ≠ [] then .error .witnessMalleated
      else (verifyWitnessProgramBy flags sc witness version program false).map fun _ => true
    | _, _ => .ok false
  let p2shWitness ←
    if flags.p2sh && isPayToScriptHash scriptPubKey then
      verifyPayToScriptHashBy flags sc scriptSig witness stack
    else .ok false
  if flags.witness && !(bareWitness || p2shWitness) && !witness.isEmpty then
    .error .witnessUnexpected
  else .ok ()

/-- The script judgment of input `i` of a transaction spending a coin list,
with the checker answers taken from a spend checker. -/
def scriptCheckBy (flags : Flags) (sc : SpendChecker) (coins : List Coin) (i : Nat) (tx : Tx) :
    Bool :=
  if coins.length ≠ tx.body.inputs.val.length then false else
  match tx.body.inputs.val[i]?, coins[i]? with
  | some input, some coin =>
    spendVerdict (verifyScriptBy flags sc input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i))
  | _, _ => false

/-- A Taproot spend is its spend-checker form at the context's own
answers. -/
theorem verifyTaproot_eq_verifyTaprootBy (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) :
    verifyTaproot flags ctx witness program =
      verifyTaprootBy flags ctx.spendChecker witness program :=
  rfl

/-- `verifyWitnessProgram` is its spend-checker form at the context's own
answers. -/
theorem verifyWitnessProgram_eq_verifyWitnessProgramBy (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    verifyWitnessProgram flags ctx witness version program isP2sh =
      verifyWitnessProgramBy flags ctx.spendChecker witness version program isP2sh :=
  rfl

/-- The P2SH step is its spend-checker form at the context's own answers. -/
theorem verifyPayToScriptHash_eq_verifyPayToScriptHashBy (flags : Flags) (ctx : SpendContext)
    (scriptSig : List UInt8) (witness stack : List (List UInt8)) :
    verifyPayToScriptHash flags ctx scriptSig witness stack =
      verifyPayToScriptHashBy flags ctx.spendChecker scriptSig witness stack :=
  rfl

/-- `verifyScript` is its spend-checker form at the context's own answers. -/
theorem verifyScript_eq_verifyScriptBy (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    verifyScript flags ctx scriptSig scriptPubKey witness =
      verifyScriptBy flags ctx.spendChecker scriptSig scriptPubKey witness :=
  rfl

/-- The script judgment of input `i` spending a coin list is its
spend-checker form at the answers of the context those coins, that index and
that transaction make. -/
theorem scriptCheck_eq_scriptCheckBy (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx) :
    scriptCheck flags coins i tx =
      scriptCheckBy flags (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩) coins i tx :=
  rfl

end BtcLean.Script
