import BtcVerified.Script.Spend.WitnessProgram

/-!
  # `VerifyScript`: the per-input spend verdict

  Bitcoin Core's `VerifyScript` (`src/script/interpreter.cpp:1958-2076`,
  v28.0) with every policy flag off (SIGPUSHONLY and CLEANSTACK are policy):

  1. the scriptSig runs under `SigVersion.base` on an empty stack; the
     scriptPubKey runs on the resulting stack (sequentially, not
     concatenated: CVE-2010-5141); the final stack must be non-empty with a
     true top (`EVAL_FALSE`);
  2. under WITNESS, a scriptPubKey that is a witness program requires an
     empty scriptSig (`WITNESS_MALLEATED`) and `verifyWitnessProgram`;
  3. under P2SH, a P2SH scriptPubKey requires a push-only scriptSig
     (`SIG_PUSHONLY`); the top of the stack the scriptSig left is the redeem
     script, which runs on the rest of that stack and must leave a true top.
     Under WITNESS, a redeem script that is a witness program requires the
     scriptSig to be exactly the single canonical push of the redeem script
     (`WITNESS_MALLEATED_P2SH`) and `verifyWitnessProgram` with
     `isP2sh = true`;
  4. under WITNESS, a non-empty witness on an input that spent no witness
     program fails (`WITNESS_UNEXPECTED`).

  Every script execution in this layer uses the same transaction checker
  (`SpendContext.signatureChecker` without annex or tapleaf hash); the
  witness layer builds the tapscript checker itself.

  Core asserts that WITNESS implies P2SH and TAPROOT implies WITNESS; the
  function here is total and simply follows Core's code on every flag set.

  `verifyLegacy` is the original rule, the scriptSig-then-scriptPubKey check
  of step 1 alone.
-/

namespace BtcVerified.Script

/-- Step 1 of `VerifyScript`, the pre-BIP16 rule: run the scriptSig, then
the scriptPubKey on its result, and require a true top element. Also returns
the stack the scriptSig left, for P2SH. -/
def verifyLegacyStacks (flags : Flags) (checker : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    Except SpendError (List (List UInt8)) :=
  match eval flags .base checker 0 scriptSig [] with
  | .error e => .error (.script e)
  | .ok stack =>
    match eval flags .base checker 0 scriptPubKey stack with
    | .error e => .error (.script e)
    | .ok [] => .error .evalFalse
    | .ok (top :: _) => if castToBool top then .ok stack else .error .evalFalse

/-- The plain scriptSig-then-scriptPubKey verdict. -/
def verifyLegacy (flags : Flags) (checker : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) : Except SpendError Unit :=
  (verifyLegacyStacks flags checker scriptSig scriptPubKey).map fun _ => ()

/-- The P2SH step: a push-only scriptSig, then the redeem script (the top of
the scriptSig's stack) on the rest, with a true top; then, under WITNESS, a
redeem script that is a witness program. Returns whether a witness program
was verified. -/
def verifyPayToScriptHash (flags : Flags) (ctx : SpendContext) (scriptSig : List UInt8)
    (witness : List (List UInt8)) (stack : List (List UInt8)) : Except SpendError Bool :=
  if !isPushOnly scriptSig then .error .sigPushOnly else
  match stack with
  -- Unreachable: the P2SH scriptPubKey fails on an empty stack.
  | [] => .error .evalFalse
  | redeemScript :: rest =>
    match eval flags .base (ctx.signatureChecker none none) 0 redeemScript rest with
    | .error e => .error (.script e)
    | .ok [] => .error .evalFalse
    | .ok (top :: _) =>
      if !castToBool top then .error .evalFalse else
      match flags.witness, witnessProgram? redeemScript with
      | true, some (version, program) =>
        if scriptSig ≠ pushEncoding redeemScript then .error .witnessMalleatedP2sh
        else (verifyWitnessProgram flags ctx witness version program true).map fun _ => true
      | _, _ => .ok false

/-- `VerifyScript` for one input: its scriptSig, the spent scriptPubKey and
its witness (bottom element first), under the consensus flags. -/
def verifyScript (flags : Flags) (ctx : SpendContext) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : Except SpendError Unit := do
  let stack ← verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig scriptPubKey
  let bareWitness ← match flags.witness, witnessProgram? scriptPubKey with
    | true, some (version, program) =>
      if scriptSig ≠ [] then .error .witnessMalleated
      else (verifyWitnessProgram flags ctx witness version program false).map fun _ => true
    | _, _ => .ok false
  let p2shWitness ←
    if flags.p2sh && isPayToScriptHash scriptPubKey then
      verifyPayToScriptHash flags ctx scriptSig witness stack
    else .ok false
  if flags.witness && !(bareWitness || p2shWitness) && !witness.isEmpty then
    .error .witnessUnexpected
  else .ok ()

end BtcVerified.Script
