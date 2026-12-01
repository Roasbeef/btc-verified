import Tests.ScriptInterpreter
import Tests.ScriptSpend.Harness

/-!
  # Policy flag tests

  Hand-written cases for each policy flag of Bitcoin Core v28.0, run at
  build time through `evalWith` (the interpreter rules) and
  `verifyWitnessProgramWith` / `verifyScriptWith` (the spend rules). Each
  flag is shown failing a script with Core's error, and the same script
  shown passing without the flag. Core's own vectors for these flags are in
  `Tests/ScriptSpend.lean`.

  Stacks are written top element first.
-/

namespace Tests.ScriptPolicy

open BtcLean BtcLean.Script Tests.ScriptInterpreter Tests.ScriptSpend

set_option linter.hashCommand false

/-- The policy flags of a list of flags. -/
def policyOf (flags : List VerifyFlag) : PolicyFlags := (VerifyFlags.ofList flags).policy

/-- Evaluate a script in Core's notation under the given policy flags and no
consensus flag. -/
def evP (policy : List VerifyFlag) (src : String) (stack : List (List UInt8) := [])
    (sigVersion : SigVersion := .base) (checker : SignatureChecker := .rejectAll)
    (weight : Int := 0) (flags : Flags := .none) : Except ScriptError (List (List UInt8)) :=
  evalWith (policyOf policy) flags sigVersion checker weight ((assemble src).getD []) stack

/-- A strict-DER signature `R = S = 1` with the given hash-type byte. -/
def derSig (hashType : String) : String := s!"0x09 0x3006020101020101{hashType}"

/-- A strict-DER signature `R = 1`, `S = n / 2 + 1` (high), hash type `ALL`. -/
def highSSig : String :=
  "0x28 0x302502010102207FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A101"

/-- A compressed key shape (33 bytes starting `02`). -/
def compressedKey : String := "0x21 0x02" ++ String.ofList (List.replicate 64 '1')

/-- An uncompressed key shape (65 bytes starting `04`). -/
def uncompressedKey : String := "0x41 0x04" ++ String.ofList (List.replicate 128 '1')

/-- A hybrid key shape (65 bytes starting `06`), which STRICTENC rejects. -/
def hybridKey : String := "0x41 0x06" ++ String.ofList (List.replicate 128 '1')

/-! ## MINIMALDATA -/

#guard failsWith (evP [.minimalData] "0x01 0x05") .minimalData
#guard okWith (evP [] "0x01 0x05") [[5]]
#guard failsWith (evP [.minimalData] "0x4c 0x01 0x07") .minimalData
#guard failsWith (evP [.minimalData] "0x4c 0x00") .minimalData
#guard okWith (evP [.minimalData] "0x01 0x11") [[0x11]]
-- A non-minimal push in an unexecuted branch is not checked.
#guard okWith (evP [.minimalData] "0 IF 0x01 0x05 ENDIF 1") [[1]]
-- A non-minimal numeric operand fails like an overlong one (Core's UNKNOWN_ERROR).
#guard failsWith (evP [.minimalData] "0x02 0x0100 1ADD") .invalidNumber
#guard okWith (evP [] "0x02 0x0100 1ADD") [[2]]
#guard failsWith (evP [.minimalData] "1 0x01 0x80 PICK") .invalidNumber

/-! ## DISCOURAGE_UPGRADABLE_NOPS -/

#guard failsWith (evP [.discourageUpgradableNops] "NOP1") .discourageUpgradableNops
#guard failsWith (evP [.discourageUpgradableNops] "NOP10") .discourageUpgradableNops
#guard okWith (evP [] "NOP10 1") [[1]]
#guard okWith (evP [.discourageUpgradableNops] "0 IF NOP1 ENDIF 1") [[1]]
-- `OP_NOP2`/`OP_NOP3` with their soft fork off are not discouraged.
#guard okWith (evP [.discourageUpgradableNops] "CHECKLOCKTIMEVERIFY CHECKSEQUENCEVERIFY 1") [[1]]

/-! ## MINIMALIF -/

#guard failsWith (evP [.minimalIf] "2 IF 1 ENDIF" (sigVersion := .witnessV0)) .minimalIf
#guard failsWith (evP [.minimalIf] "0x01 0x00 NOTIF 1 ENDIF" (sigVersion := .witnessV0))
  .minimalIf
#guard okWith (evP [.minimalIf] "1 IF 1 ENDIF" (sigVersion := .witnessV0)) [[1]]
#guard okWith (evP [] "2 IF 1 ENDIF" (sigVersion := .witnessV0)) [[1]]
-- Legacy scripts are not affected; tapscript has its own consensus rule.
#guard okWith (evP [.minimalIf] "2 IF 1 ENDIF") [[1]]
#guard failsWith (evP [] "2 IF 1 ENDIF" (sigVersion := .tapscript)) .tapscriptMinimalIf

/-! ## CONST_SCRIPTCODE -/

#guard failsWith (evP [.constScriptcode] "1 0 IF CODESEPARATOR ENDIF") .opCodeSeparator
#guard okWith (evP [] "1 0 IF CODESEPARATOR ENDIF") [[1]]
#guard okWith (evP [.constScriptcode] "1 CODESEPARATOR" (sigVersion := .witnessV0)) [[1]]
-- The signature's push occurs in the script code.
#guard failsWith (evP [.constScriptcode] "0x01 0x07 0x01 0x07 DROP 1 CHECKSIG")
  .sigFindAndDelete
#guard okWith (evP [] "0x01 0x07 0x01 0x07 DROP 1 CHECKSIG") [[]]
#guard failsWith (evP [.constScriptcode] "0 0x01 0x07 1 0x01 0x07 1 CHECKMULTISIG")
  .sigFindAndDelete
#guard okWith (evP [.constScriptcode] "CHECKSIG" (stack := [[1], [7]])) [[]]

/-! ## NULLFAIL -/

#guard failsWith (evP [.nullFail] "1 1 CHECKSIG") .sigNullFail
#guard okWith (evP [.nullFail] "0 1 CHECKSIG") [[]]
#guard okWith (evP [] "1 1 CHECKSIG") [[]]
#guard failsWith (evP [.nullFail] "0 1 1 1 1 CHECKMULTISIG") .sigNullFail
#guard okWith (evP [.nullFail] "0 0 1 1 1 CHECKMULTISIG") [[]]
#guard okWith (evP [.nullFail] "1 1 CHECKSIG" (checker := equalityChecker)) [[1]]

/-! ## STRICTENC, LOW_S and DERSIG -/

-- STRICTENC and LOW_S imply the DER check.
#guard failsWith (evP [.strictEnc] s!"1 {compressedKey} CHECKSIG") .sigDer
#guard failsWith (evP [.lowS] s!"1 {compressedKey} CHECKSIG") .sigDer
#guard okWith (evP [] s!"1 {compressedKey} CHECKSIG") [[]]
#guard failsWith (evP [.strictEnc] s!"{derSig "05"} {compressedKey} CHECKSIG") .sigHashType
#guard okWith (evP [.strictEnc] s!"{derSig "81"} {compressedKey} CHECKSIG") [[]]
#guard okWith (evP [] s!"{derSig "05"} {compressedKey} CHECKSIG" (flags := .all)) [[]]
#guard failsWith (evP [.lowS] s!"{highSSig} {compressedKey} CHECKSIG") .sigHighS
#guard okWith (evP [.lowS] s!"{derSig "01"} {compressedKey} CHECKSIG") [[]]
#guard okWith (evP [.strictEnc] s!"{highSSig} {compressedKey} CHECKSIG") [[]]
-- STRICTENC checks the key shape, even after an empty signature.
#guard failsWith (evP [.strictEnc] s!"0 {hybridKey} CHECKSIG") .pubkeyType
#guard okWith (evP [.strictEnc] s!"0 {uncompressedKey} CHECKSIG") [[]]
#guard okWith (evP [] s!"0 {hybridKey} CHECKSIG") [[]]
-- In a multisig walk the signature is checked before the key, and only keys
-- the walk reaches are checked.
#guard failsWith (evP [.strictEnc] s!"0 1 1 {hybridKey} 1 CHECKMULTISIG") .sigDer
#guard failsWith (evP [.strictEnc] s!"0 0 1 {hybridKey} 1 CHECKMULTISIG") .pubkeyType
#guard okWith (evP [.strictEnc] s!"0 0 {hybridKey} 1 CHECKMULTISIG") [[1]]

/-! ## WITNESS_PUBKEYTYPE -/

#guard failsWith (evP [.witnessPubkeyType] s!"0 {uncompressedKey} CHECKSIG"
  (sigVersion := .witnessV0)) .witnessPubkeyType
#guard okWith (evP [.witnessPubkeyType] s!"0 {compressedKey} CHECKSIG"
  (sigVersion := .witnessV0)) [[]]
#guard okWith (evP [.witnessPubkeyType] s!"0 {uncompressedKey} CHECKSIG") [[]]

/-! ## DISCOURAGE_UPGRADABLE_PUBKEYTYPE -/

#guard failsWith (evP [.discourageUpgradablePubkeyType] s!"0x40 0x{String.ofList
  (List.replicate 128 '1')} 0x01 0x05 CHECKSIG" (sigVersion := .tapscript) (weight := 100))
  .discourageUpgradablePubkeyType
#guard okWith (evP [] s!"0x40 0x{String.ofList (List.replicate 128 '1')} 0x01 0x05 CHECKSIG"
  (sigVersion := .tapscript) (weight := 100)) [[1]]
-- The empty-key rule comes first.
#guard failsWith (evP [.discourageUpgradablePubkeyType] "0 0 CHECKSIG"
  (sigVersion := .tapscript)) .pubkeyType

/-! ## Spend rules -/

/-- A spending context: Core's crediting and spending transactions for an
empty scriptPubKey. -/
def testContext : SpendContext :=
  match creditingTx [] 0 with
  | none => ⟨[], 0, .empty 1 0⟩
  | some credit =>
    match spendingTx credit [] [] 0 with
    | none => ⟨[], 0, .empty 1 0⟩
    | some spend => ⟨credit.body.outputs.val, 0, spend⟩

/-- `verifyScriptWith` under the given flags, by name. -/
def verifyP (flags : List VerifyFlag) (scriptSig scriptPubKey : String)
    (witness : List (List UInt8) := []) : String :=
  let v := VerifyFlags.ofList flags
  resultName (verifyScriptWith v.policy v.consensus testContext ((assemble scriptSig).getD [])
    ((assemble scriptPubKey).getD []) witness)

-- SIGPUSHONLY: any scriptSig, not only a P2SH one, must be push-only.
#guard verifyP [.sigPushOnly] "1 DUP" "EQUAL" == "SIG_PUSHONLY"
#guard verifyP [] "1 DUP" "EQUAL" == "OK"
-- CLEANSTACK: exactly one element at the end.
#guard verifyP [.cleanStack, .p2sh, .witness] "1 1" "" == "CLEANSTACK"
#guard verifyP [.p2sh, .witness] "1 1" "" == "OK"
#guard verifyP [.cleanStack, .p2sh, .witness] "1" "" == "OK"

/-- `verifyWitnessProgramWith` under the given flags, by name. -/
def witnessP (flags : List VerifyFlag) (version : Nat) (program : List UInt8)
    (isP2sh : Bool := false) (witness : List (List UInt8) := []) : String :=
  let v := VerifyFlags.ofList flags
  resultName (verifyWitnessProgramWith v.policy v.consensus testContext witness version program
    isP2sh)

-- DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM, with the pay-to-anchor exception.
#guard witnessP [.discourageUpgradableWitnessProgram] 2 (List.replicate 20 0) ==
  "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM"
#guard witnessP [] 2 (List.replicate 20 0) == "OK"
#guard witnessP [.discourageUpgradableWitnessProgram] 1 [0x4e, 0x73] == "OK"
#guard witnessP [.discourageUpgradableWitnessProgram] 1 [0x4e, 0x73] (isP2sh := true) ==
  "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM"
#guard witnessP [.discourageUpgradableWitnessProgram, .taproot] 1 (List.replicate 32 0)
  (isP2sh := true) == "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM"

-- DISCOURAGE_OP_SUCCESS: a tapscript reaching `OP_SUCCESS80`.
#guard resultName (executeWitnessScriptWith (policyOf [.discourageOpSuccess]) .none .tapscript
  .rejectAll 100 [0x50] []) == "DISCOURAGE_OP_SUCCESS"
#guard resultName (executeWitnessScriptWith (policyOf []) .none .tapscript .rejectAll 100 [0x50]
  []) == "OK"

/-- The x-only generator, a valid internal key. -/
def internalKey : List UInt8 :=
  ScriptSpend.hex "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"

/-- A single-leaf script tree with leaf version `0xc2` and script `OP_1`: the
output key and the control block of its script path. -/
def upgradableLeaf : Option (List UInt8 × List UInt8) :=
  (Taproot.tweakPubKey internalKey (Taproot.tapLeafHash 0xc2 [0x51])).map fun (odd, key) =>
    (key, (0xc2 ||| if odd then 1 else 0) :: internalKey)

-- DISCOURAGE_UPGRADABLE_TAPROOT_VERSION: a script path with leaf version 0xc2.
#guard upgradableLeaf.any fun (key, control) =>
  witnessP [.taproot, .discourageUpgradableTaprootVersion] 1 key (witness := [[0x51], control]) ==
    "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION"
#guard upgradableLeaf.any fun (key, control) =>
  witnessP [.taproot] 1 key (witness := [[0x51], control]) == "OK"

end Tests.ScriptPolicy
