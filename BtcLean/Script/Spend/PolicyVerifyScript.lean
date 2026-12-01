import BtcLean.Script.Spend.PolicyWitnessProgram
import BtcLean.Script.Spend.VerifyScript

/-!
  # `VerifyScript` under every script verification flag

  Bitcoin Core's `VerifyScript` (`src/script/interpreter.cpp:1958-2076`,
  v28.0) with the policy flags as well as the consensus flags. It is the
  consensus rule `verifyScript` (see `VerifyScript`) with:

  * SIGPUSHONLY: a scriptSig that is not push-only fails before anything runs
    (`:1968-1970`, `SIG_PUSHONLY`);
  * every script execution under `evalWith p`, and the witness programs
    under `verifyWitnessProgramWith p`;
  * CLEANSTACK: after the P2SH step, the stack must hold exactly one element
    (`:2056-2064`, `CLEANSTACK`). The stack is the one the scriptPubKey left,
    or the one the redeem script left after a P2SH spend; a spent witness
    program counts as one element (Core resizes the stack to one,
    `:2002-2004, 2045-2047`).

  Core asserts that CLEANSTACK comes with P2SH and WITNESS
  (`:2059-2060`); `verifyScriptWith` is total and follows Core's code on
  every flag set (`VerifyFlags.ValidCombination` states the assertion).
  With `PolicyFlags.none` it is `verifyScript`
  (`PolicyProperties.verifyScriptWith_none`).
-/

namespace BtcLean.Script

/-- The pre-BIP16 rule under the policy flags: run the scriptSig, then the
scriptPubKey on its result, and require a true top element. Returns the
stack the scriptSig left (for P2SH) and the final stack (for CLEANSTACK). -/
def verifyLegacyStacksWith (p : PolicyFlags) (flags : Flags) (checker : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    Except SpendError (List (List UInt8) × List (List UInt8)) :=
  match evalWith p flags .base checker 0 scriptSig [] with
  | .error e => .error (.script e)
  | .ok stack =>
    match evalWith p flags .base checker 0 scriptPubKey stack with
    | .error e => .error (.script e)
    | .ok [] => .error .evalFalse
    | .ok (top :: rest) => if castToBool top then .ok (stack, top :: rest) else .error .evalFalse

/-- The P2SH step under the policy flags. Returns whether a witness program
was verified and the size of the final stack (one after a witness
program). -/
def verifyPayToScriptHashWith (p : PolicyFlags) (flags : Flags) (ctx : SpendContext)
    (scriptSig : List UInt8) (witness : List (List UInt8)) (stack : List (List UInt8)) :
    Except SpendError (Bool × Nat) :=
  if !isPushOnly scriptSig then .error .sigPushOnly else
  match stack with
  | [] => .error .evalFalse
  | redeemScript :: rest =>
    match evalWith p flags .base (ctx.signatureChecker none none) 0 redeemScript rest with
    | .error e => .error (.script e)
    | .ok [] => .error .evalFalse
    | .ok (top :: final) =>
      if !castToBool top then .error .evalFalse else
      match flags.witness, witnessProgram? redeemScript with
      | true, some (version, program) =>
        if scriptSig ≠ pushEncoding redeemScript then .error .witnessMalleatedP2sh
        else (verifyWitnessProgramWith p flags ctx witness version program true).map
          fun _ => (true, 1)
      | _, _ => .ok (false, final.length + 1)

/-- The bare witness step under the policy flags (`interpreter.cpp:1989-2006`):
under WITNESS, a scriptPubKey that is a witness program needs an empty
scriptSig and `verifyWitnessProgramWith`. Returns whether a witness program
was verified. -/
def verifyBareWitnessWith (p : PolicyFlags) (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    Except SpendError Bool :=
  match flags.witness, witnessProgram? scriptPubKey with
  | true, some (version, program) =>
    if scriptSig ≠ [] then .error .witnessMalleated
    else (verifyWitnessProgramWith p flags ctx witness version program false).map fun _ => true
  | _, _ => .ok false

/-- The P2SH step under the policy flags when it applies (`interpreter.cpp:2008`),
otherwise no witness program and the final stack size so far (one after a
bare witness program). -/
def verifyPayToScriptHashStepWith (p : PolicyFlags) (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness stack final : List (List UInt8))
    (bareWitness : Bool) : Except SpendError (Bool × Nat) :=
  if flags.p2sh && isPayToScriptHash scriptPubKey then
    verifyPayToScriptHashWith p flags ctx scriptSig witness stack
  else .ok (false, if bareWitness then 1 else final.length)

/-- The checks after the P2SH step (`interpreter.cpp:2056-2073`): CLEANSTACK
on the final stack size, then, under WITNESS, no witness on an input that
spent no witness program. -/
def verifyFinalChecksWith (p : PolicyFlags) (flags : Flags) (witness : List (List UInt8))
    (bareWitness p2shWitness : Bool) (size : Nat) : Except SpendError Unit :=
  if p.cleanStack && size != 1 then .error .cleanStack else
  if flags.witness && !(bareWitness || p2shWitness) && !witness.isEmpty then
    .error .witnessUnexpected
  else .ok ()

/-- `VerifyScript` for one input under the policy flags `p` and the consensus
flags: its scriptSig, the spent scriptPubKey and its witness (bottom element
first). -/
def verifyScriptWith (p : PolicyFlags) (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    Except SpendError Unit := do
  if p.sigPushOnly && !isPushOnly scriptSig then .error .sigPushOnly else
  let (stack, final) ←
    verifyLegacyStacksWith p flags (ctx.signatureChecker none none) scriptSig scriptPubKey
  let bareWitness ← verifyBareWitnessWith p flags ctx scriptSig scriptPubKey witness
  let (p2shWitness, size) ← verifyPayToScriptHashStepWith p flags ctx scriptSig scriptPubKey
    witness stack final bareWitness
  verifyFinalChecksWith p flags witness bareWitness p2shWitness size

end BtcLean.Script
