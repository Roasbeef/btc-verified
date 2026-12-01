import BtcLean.Script.Interpreter.Signature
import BtcLean.Script.Interpreter.PolicyFlags
import BtcLean.Script.Interpreter.PolicyEncoding
import BtcLean.Script.Interpreter.PolicyOperations

/-!
  # Signature opcodes under the policy flags

  The signature opcodes of `Signature` with every policy rule Bitcoin Core
  v28.0 applies inside them (`src/script/interpreter.cpp:200-404,
  1058-1214`), in Core's order:

  * `checkSignatureEncodingWith` is `CheckSignatureEncoding` (`:200-215`): an
    empty signature passes; under DERSIG, LOW_S or STRICTENC a non-empty one
    must be strict DER (`SIG_DER`); under LOW_S its `S` must be low
    (`SIG_HIGH_S`); under STRICTENC its hash type must be defined
    (`SIG_HASHTYPE`).
  * `checkPubKeyEncodingWith` is `CheckPubKeyEncoding` (`:217-226`): under
    STRICTENC the key is compressed or uncompressed (`PUBKEYTYPE`); under
    WITNESS_PUBKEYTYPE a witness v0 key is compressed (`WITNESS_PUBKEYTYPE`).
  * Legacy and witness v0 checks (`EvalChecksigPreTapscript`, `:321-344`):
    under `SigVersion.base` the signature's push is first deleted from the
    script code, and under CONST_SCRIPTCODE a deletion that removed anything
    fails (`SIG_FINDANDDELETE`); then the signature and key encodings; then
    the check; under NULLFAIL a failed check with a non-empty signature
    fails (`SIG_NULLFAIL`). Core's `FindAndDelete` returns the number of
    deletions; a deletion of the (never empty) signature push removed
    something exactly when the script code changed, which is what is tested
    here.
  * Tapscript (`EvalChecksigTapscript`, `:346-384`): under
    DISCOURAGE_UPGRADABLE_PUBKEYTYPE a non-empty key that is not 32 bytes
    fails (`DISCOURAGE_UPGRADABLE_PUBKEYTYPE`), after the budget and
    empty-key rules.
  * `OP_CHECKMULTISIG` (`:1104-1214`): the counts are read under
    MINIMALDATA; each signature's push is deleted, top first, and under
    CONST_SCRIPTCODE the first deletion that removes anything fails; each
    step of the walk checks the current signature's and key's encodings
    before the check (so under STRICTENC the walk order is observable);
    after a failed walk NULLFAIL requires every signature to be empty; then
    the dummy rule.
  * `OP_CHECKSIGADD` reads its number under MINIMALDATA (`:1092`).

  With `PolicyFlags.none` every function here is its consensus counterpart;
  `PolicyProperties` proves it.
-/

namespace BtcLean.Script

namespace Interpreter

/-- `CheckSignatureEncoding` (`interpreter.cpp:200-215`). The policy flags
come first in each condition so that with them off the test is the consensus
one, `checkSignatureEncoding`. -/
def checkSignatureEncodingWith (p : PolicyFlags) (flags : Flags) (sig : List UInt8) :
    Except ScriptError Unit :=
  if (p.strictEnc || p.lowS || flags.derSig) && !sig.isEmpty && !isValidSignatureEncoding sig
  then .error .sigDer
  else if p.lowS && !sig.isEmpty && !isLowS sig then .error .sigHighS
  else if p.strictEnc && !sig.isEmpty && !isDefinedHashtypeSignature sig then .error .sigHashType
  else .ok ()

/-- `CheckPubKeyEncoding` (`interpreter.cpp:217-226`). -/
def checkPubKeyEncodingWith (p : PolicyFlags) (sigVersion : SigVersion) (pubkey : List UInt8) :
    Except ScriptError Unit :=
  if p.strictEnc && !isCompressedOrUncompressedPubKey pubkey then .error .pubkeyType
  else if p.witnessPubkeyType && decide (sigVersion = .witnessV0) && !isCompressedPubKey pubkey
  then .error .witnessPubkeyType
  else .ok ()

/-- One signature check for `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` and
`OP_CHECKSIGADD` under the policy flags (`EvalChecksig`,
`interpreter.cpp:321-404`). -/
def checkSignatureWith (p : PolicyFlags) (ctx : Context) (s : ExecState)
    (sig pubkey : List UInt8) : Except ScriptError (Bool × ExecState) :=
  match ctx.sigVersion with
  | .base => do
    let code := findAndDelete (scriptCode ctx s) (pushEncoding sig)
    if p.constScriptcode && decide (code ≠ scriptCode ctx s) then .error .sigFindAndDelete else
    checkSignatureEncodingWith p ctx.flags sig
    checkPubKeyEncodingWith p ctx.sigVersion pubkey
    let success := ctx.checker.checkEcdsa sig pubkey code .base
    if p.nullFail && !success && !sig.isEmpty then .error .sigNullFail else
    .ok (success, s)
  | .witnessV0 => do
    checkSignatureEncodingWith p ctx.flags sig
    checkPubKeyEncodingWith p ctx.sigVersion pubkey
    let success := ctx.checker.checkEcdsa sig pubkey (scriptCode ctx s) .witnessV0
    if p.nullFail && !success && !sig.isEmpty then .error .sigNullFail else
    .ok (success, s)
  | .tapscript => do
    let success := !sig.isEmpty
    let weight := if success then s.validationWeight - 50 else s.validationWeight
    if success && decide (weight < 0) then .error .tapscriptValidationWeight else
    let s := { s with validationWeight := weight }
    if pubkey.isEmpty then .error .pubkeyType else
    if pubkey.length = 32 && success &&
        !ctx.checker.checkSchnorr sig pubkey (codeSeparatorPosition s) then
      .error .schnorrSignature
    else if p.discourageUpgradablePubkeyType && pubkey.length != 32 then
      .error .discourageUpgradablePubkeyType
    else .ok (success, s)

/-- `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` under the policy flags
(`interpreter.cpp:1058-1081`). -/
def checkSigWith (p : PolicyFlags) (ctx : Context) (verify : Bool) (s : ExecState) :
    Except ScriptError ExecState :=
  match s.stack with
  | pubkey :: sig :: rest => do
    let (success, s) ← checkSignatureWith p ctx s sig pubkey
    if verify then
      if success then .ok { s with stack := rest } else .error .checkSigVerify
    else .ok { s with stack := encodeBool success :: rest }
  | _ => .error .invalidStackOperation

/-- `OP_CHECKSIGADD` under the policy flags (`interpreter.cpp:1083-1102`). -/
def checkSigAddWith (p : PolicyFlags) (ctx : Context) (s : ExecState) :
    Except ScriptError ExecState :=
  if ctx.sigVersion ≠ .tapscript then .error .badOpcode else
  match s.stack with
  | pubkey :: num :: sig :: rest => do
    let n ← readNumberWith p.minimalData num
    let (success, s) ← checkSignatureWith p ctx s sig pubkey
    .ok { s with stack := ScriptNum.encode (n + if success then 1 else 0) :: rest }
  | _ => .error .invalidStackOperation

/-- The `OP_CHECKMULTISIG` walk under the policy flags
(`interpreter.cpp:1151-1180`): each step checks the current signature's and
key's encodings, then the signature. -/
def matchSignaturesWith (p : PolicyFlags) (ctx : Context) (code : List UInt8) :
    (sigs keys : List (List UInt8)) → Except ScriptError Bool
  | [], _ => .ok true
  | _ :: _, [] => .ok false
  | sig :: sigs, key :: keys => do
    checkSignatureEncodingWith p ctx.flags sig
    checkPubKeyEncodingWith p ctx.sigVersion key
    if ctx.checker.checkEcdsa sig key code ctx.sigVersion then
      if keys.length < sigs.length then .ok false else matchSignaturesWith p ctx code sigs keys
    else
      if keys.length < sigs.length + 1 then .ok false
      else matchSignaturesWith p ctx code (sig :: sigs) keys

/-- Delete each signature's push from the script code, top signature first
(`interpreter.cpp:1137-1149`); with `strict` (CONST_SCRIPTCODE) the first
deletion that removes anything fails with `sigFindAndDelete`. -/
def deleteSignatures (strict : Bool) (code : List UInt8) :
    List (List UInt8) → Except ScriptError (List UInt8)
  | [] => .ok code
  | sig :: sigs =>
    let code' := findAndDelete code (pushEncoding sig)
    if strict && decide (code' ≠ code) then .error .sigFindAndDelete
    else deleteSignatures strict code' sigs

/-- `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` under the policy flags
(`interpreter.cpp:1104-1214`). -/
def checkMultiSigWith (p : PolicyFlags) (ctx : Context) (verify : Bool) (s : ExecState) :
    Except ScriptError ExecState :=
  if ctx.sigVersion = .tapscript then .error .tapscriptCheckMultiSig else
  match s.stack with
  | [] => .error .invalidStackOperation
  | keyCountItem :: _ => do
    let keyCount ← readNumberWith p.minimalData keyCountItem
    if keyCount < 0 ∨ 20 < keyCount then .error .pubkeyCount else
    let keys := keyCount.toNat
    if 201 < s.opCount + keys then .error .opCount else
    let s := { s with opCount := s.opCount + keys }
    match s.stack[keys + 1]? with
    | none => .error .invalidStackOperation
    | some sigCountItem => do
      let sigCount ← readNumberWith p.minimalData sigCountItem
      if sigCount < 0 ∨ keyCount < sigCount then .error .sigCount else
      let sigs := sigCount.toNat
      match s.stack[keys + sigs + 2]? with
      | none => .error .invalidStackOperation
      | some dummy => do
        let pubkeys := (s.stack.drop 1).take keys
        let signatures := (s.stack.drop (keys + 2)).take sigs
        let code ←
          if ctx.sigVersion = .base then
            deleteSignatures p.constScriptcode (scriptCode ctx s) signatures
          else .ok (scriptCode ctx s)
        let success ← matchSignaturesWith p ctx code signatures pubkeys
        if p.nullFail && !success && signatures.any (!·.isEmpty) then .error .sigNullFail else
        if ctx.flags.nullDummy && !dummy.isEmpty then .error .sigNullDummy else
        let rest := s.stack.drop (keys + sigs + 3)
        if verify then
          if success then .ok { s with stack := rest } else .error .checkMultiSigVerify
        else .ok { s with stack := encodeBool success :: rest }

end Interpreter

end BtcLean.Script
