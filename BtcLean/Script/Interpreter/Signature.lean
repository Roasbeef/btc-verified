import BtcLean.Script.Interpreter.Operations
import BtcLean.Script.Interpreter.Context
import BtcLean.Script.Interpreter.FindAndDelete
import BtcLean.Script.Interpreter.SignatureEncoding

/-!
  # Signature opcodes

  `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`, `OP_CHECKSIGADD`, `OP_CHECKMULTISIG` and
  `OP_CHECKMULTISIGVERIFY` (`src/script/interpreter.cpp:320-404, 1058-1214`,
  v28.0). The interpreter decides which failures abort the script and asks
  the `SignatureChecker` the yes/no questions, and for a failed Schnorr
  check which of Core's three Schnorr error codes it is.

  Legacy and witness v0 (`EvalChecksigPreTapscript`): a non-empty signature
  that is not strict DER aborts under DERSIG; otherwise a failed check pushes
  false. The script code is the script after the last executed
  `OP_CODESEPARATOR`; under `SigVersion.base` every canonical push of the
  signature (for `OP_CHECKMULTISIG`, of every signature, nearest the top
  first) is removed from it first. NULLFAIL, LOW_S, STRICTENC,
  WITNESS_PUBKEYTYPE and CONST_SCRIPTCODE are policy and are off.

  Tapscript (`EvalChecksigTapscript`, BIP342): a non-empty signature spends 50
  units of the validation-weight budget and aborts when the budget goes
  negative; an empty key aborts; a 32-byte key with a non-empty signature
  aborts, with the error the checker reports, unless the Schnorr check
  passes; any other key type is an unknown key type, which succeeds exactly
  when the signature is non-empty (its DISCOURAGE flag is policy). An empty
  signature pushes false.

  `OP_CHECKMULTISIG` reads up to 20 keys and as many signatures, adds the key
  count to the opcode count, then walks keys and signatures from the top
  down: each key is tried against the current signature, a match moves to
  the next signature, and the walk fails as soon as fewer keys than
  signatures remain. It then consumes one extra element, which BIP147
  (NULLDUMMY) requires to be empty. In tapscript it is disabled.

  Checked claims:
  * `matchSignatures_nil`: matching no signatures succeeds for any keys.
-/

namespace BtcLean.Script

namespace Interpreter

/-- The script code signature checks commit to: the script from the byte
after the last executed `OP_CODESEPARATOR`, or the whole script
(`pbegincodehash`, `interpreter.cpp:421, 1053`). -/
def scriptCode (ctx : Context) (s : ExecState) : List UInt8 :=
  ctx.script.drop ((s.codeSeparator.map (·.byteAfter)).getD 0)

/-- The tapscript opcode position of the last executed `OP_CODESEPARATOR`, or
`0xFFFFFFFF` if none (`m_codeseparator_pos`, `interpreter.cpp:433, 1054`). -/
def codeSeparatorPosition (s : ExecState) : UInt32 :=
  ((s.codeSeparator.bind (·.tapPosition))).getD 0xFFFFFFFF

/-- The consensus encoding rule for ECDSA signatures: under DERSIG a
non-empty signature must be strict DER (`CheckSignatureEncoding`,
`interpreter.cpp:200-215`, with LOW_S and STRICTENC off). -/
def checkSignatureEncoding (flags : Flags) (sig : List UInt8) : Except ScriptError Unit :=
  if flags.derSig && !sig.isEmpty && !isValidSignatureEncoding sig then .error .sigDer
  else .ok ()

/-- One signature check for `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` and
`OP_CHECKSIGADD` (`EvalChecksig`, `interpreter.cpp:386-404`): fail, or
report whether the signature verified, with the updated budget. -/
def checkSignature (ctx : Context) (s : ExecState) (sig pubkey : List UInt8) :
    Except ScriptError (Bool × ExecState) :=
  match ctx.sigVersion with
  | .base => do
    checkSignatureEncoding ctx.flags sig
    let code := findAndDelete (scriptCode ctx s) (pushEncoding sig)
    .ok (ctx.checker.checkEcdsa sig pubkey code .base, s)
  | .witnessV0 => do
    checkSignatureEncoding ctx.flags sig
    .ok (ctx.checker.checkEcdsa sig pubkey (scriptCode ctx s) .witnessV0, s)
  | .tapscript => do
    let success := !sig.isEmpty
    let weight := if success then s.validationWeight - 50 else s.validationWeight
    if success && decide (weight < 0) then .error .tapscriptValidationWeight else
    let s := { s with validationWeight := weight }
    if pubkey.isEmpty then .error .pubkeyType else
    if pubkey.length = 32 && success then
      ctx.checker.checkSchnorr sig pubkey (codeSeparatorPosition s)
    .ok (success, s)

/-- `OP_CHECKSIG` (`verify = false`) and `OP_CHECKSIGVERIFY`
(`verify = true`) on `(sig pubkey -- bool)` (`interpreter.cpp:1058-1081`). -/
def checkSig (ctx : Context) (verify : Bool) (s : ExecState) : Except ScriptError ExecState :=
  match s.stack with
  | pubkey :: sig :: rest => do
    let (success, s) ← checkSignature ctx s sig pubkey
    if verify then
      if success then .ok { s with stack := rest } else .error .checkSigVerify
    else .ok { s with stack := encodeBool success :: rest }
  | _ => .error .invalidStackOperation

/-- `OP_CHECKSIGADD (sig n pubkey -- n + success)`, tapscript only
(`interpreter.cpp:1083-1102`). -/
def checkSigAdd (ctx : Context) (s : ExecState) : Except ScriptError ExecState :=
  if ctx.sigVersion ≠ .tapscript then .error .badOpcode else
  match s.stack with
  | pubkey :: num :: sig :: rest => do
    let n ← readNumber num
    let (success, s) ← checkSignature ctx s sig pubkey
    .ok { s with stack := ScriptNum.encode (n + if success then 1 else 0) :: rest }
  | _ => .error .invalidStackOperation

/-- The `OP_CHECKMULTISIG` walk (`interpreter.cpp:1151-1180`): signatures and
keys top first. The current key is tried against the current signature; a
match advances both, a miss advances only the key, and the walk fails once
more signatures than keys remain. A non-DER signature that is reached aborts
under DERSIG. -/
def matchSignatures (ctx : Context) (code : List UInt8) :
    (sigs keys : List (List UInt8)) → Except ScriptError Bool
  | [], _ => .ok true
  | _ :: _, [] => .ok false
  | sig :: sigs, key :: keys => do
    checkSignatureEncoding ctx.flags sig
    if ctx.checker.checkEcdsa sig key code ctx.sigVersion then
      if keys.length < sigs.length then .ok false else matchSignatures ctx code sigs keys
    else
      if keys.length < sigs.length + 1 then .ok false
      else matchSignatures ctx code (sig :: sigs) keys

/-- Matching no signatures succeeds for any keys. -/
theorem matchSignatures_nil (ctx : Context) (code : List UInt8) (keys : List (List UInt8)) :
    matchSignatures ctx code [] keys = .ok true := by
  cases keys <;> rfl

/-- `OP_CHECKMULTISIG` (`verify = false`) and `OP_CHECKMULTISIGVERIFY`
(`verify = true`) on `(dummy sig_m … sig_1 m key_n … key_1 n -- bool)`
(`interpreter.cpp:1104-1214`). -/
def checkMultiSig (ctx : Context) (verify : Bool) (s : ExecState) :
    Except ScriptError ExecState :=
  if ctx.sigVersion = .tapscript then .error .tapscriptCheckMultiSig else
  match s.stack with
  | [] => .error .invalidStackOperation
  | keyCountItem :: _ => do
    let keyCount ← readNumber keyCountItem
    if keyCount < 0 ∨ 20 < keyCount then .error .pubkeyCount else
    let keys := keyCount.toNat
    if 201 < s.opCount + keys then .error .opCount else
    let s := { s with opCount := s.opCount + keys }
    match s.stack[keys + 1]? with
    | none => .error .invalidStackOperation
    | some sigCountItem => do
      let sigCount ← readNumber sigCountItem
      if sigCount < 0 ∨ keyCount < sigCount then .error .sigCount else
      let sigs := sigCount.toNat
      -- Core's bound includes the extra (dummy) element.
      match s.stack[keys + sigs + 2]? with
      | none => .error .invalidStackOperation
      | some dummy => do
        let pubkeys := (s.stack.drop 1).take keys
        let signatures := (s.stack.drop (keys + 2)).take sigs
        let code :=
          if ctx.sigVersion = .base then
            signatures.foldl (fun code sig => findAndDelete code (pushEncoding sig))
              (scriptCode ctx s)
          else scriptCode ctx s
        let success ← matchSignatures ctx code signatures pubkeys
        if ctx.flags.nullDummy && !dummy.isEmpty then .error .sigNullDummy else
        let rest := s.stack.drop (keys + sigs + 3)
        if verify then
          if success then .ok { s with stack := rest } else .error .checkMultiSigVerify
        else .ok { s with stack := encodeBool success :: rest }

end Interpreter

end BtcLean.Script
