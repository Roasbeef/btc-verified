/-!
  # The script verification flags, one by one

  Bitcoin Core v28.0 defines 21 script verification flags, bits 0 to 20 of
  the `unsigned int` flag word every `VerifyScript` and `EvalScript` call
  takes (`src/script/interpreter.h:45-149`). Seven are soft-fork activations
  and therefore consensus (`P2SH`, `DERSIG`, `NULLDUMMY`,
  `CHECKLOCKTIMEVERIFY`, `CHECKSEQUENCEVERIFY`, `WITNESS`, `TAPROOT`); the
  other fourteen are relay policy. `VerifyFlag` names each one, with Core's
  bit position and Core's test-file name (`src/test/transaction_tests.cpp:50-72`).

  Checked claims:
  * `VerifyFlag.bit_injective`: distinct flags have distinct bits.
  * `VerifyFlag.bit_lt`: every bit is below 21.
  * `VerifyFlag.ofName?_name`: a flag's name decodes to the flag.
  * `VerifyFlag.mem_all`: `VerifyFlag.all` lists every flag.
  * `VerifyFlag.all_getElem?_bit`: `VerifyFlag.all` lists the flags in bit
    order.
-/

namespace BtcLean.Script

/-- One of Bitcoin Core v28.0's script verification flags
(`SCRIPT_VERIFY_*`, `interpreter.h:45-149`). -/
inductive VerifyFlag where
  /-- `SCRIPT_VERIFY_P2SH`, bit 0: BIP16 pay-to-script-hash (consensus). -/
  | p2sh
  /-- `SCRIPT_VERIFY_STRICTENC`, bit 1: DER signatures with a defined hash type
  and compressed or uncompressed keys (policy). -/
  | strictEnc
  /-- `SCRIPT_VERIFY_DERSIG`, bit 2: BIP66 strict DER signatures (consensus). -/
  | derSig
  /-- `SCRIPT_VERIFY_LOW_S`, bit 3: DER signatures with `S ≤ n / 2` (policy). -/
  | lowS
  /-- `SCRIPT_VERIFY_NULLDUMMY`, bit 4: BIP147 empty multisig dummy
  (consensus). -/
  | nullDummy
  /-- `SCRIPT_VERIFY_SIGPUSHONLY`, bit 5: push-only scriptSigs (policy). -/
  | sigPushOnly
  /-- `SCRIPT_VERIFY_MINIMALDATA`, bit 6: minimal pushes and numbers (policy). -/
  | minimalData
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS`, bit 7: executed `OP_NOP1`,
  `OP_NOP4..10` fail (policy). -/
  | discourageUpgradableNops
  /-- `SCRIPT_VERIFY_CLEANSTACK`, bit 8: exactly one final stack element
  (policy). -/
  | cleanStack
  /-- `SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY`, bit 9: BIP65 (consensus). -/
  | checkLockTimeVerify
  /-- `SCRIPT_VERIFY_CHECKSEQUENCEVERIFY`, bit 10: BIP112 (consensus). -/
  | checkSequenceVerify
  /-- `SCRIPT_VERIFY_WITNESS`, bit 11: BIP141 (consensus). -/
  | witness
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM`, bit 12: unknown
  witness programs fail (policy). -/
  | discourageUpgradableWitnessProgram
  /-- `SCRIPT_VERIFY_MINIMALIF`, bit 13: witness v0 `OP_IF` arguments are empty
  or `0x01` (policy). -/
  | minimalIf
  /-- `SCRIPT_VERIFY_NULLFAIL`, bit 14: a failed signature check needs empty
  signatures (policy). -/
  | nullFail
  /-- `SCRIPT_VERIFY_WITNESS_PUBKEYTYPE`, bit 15: compressed keys in witness v0
  (policy). -/
  | witnessPubkeyType
  /-- `SCRIPT_VERIFY_CONST_SCRIPTCODE`, bit 16: no `OP_CODESEPARATOR` and no
  `FindAndDelete` hit in legacy scripts (policy). -/
  | constScriptcode
  /-- `SCRIPT_VERIFY_TAPROOT`, bit 17: BIP341/BIP342 (consensus). -/
  | taproot
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_TAPROOT_VERSION`, bit 18: unknown
  leaf versions fail (policy). -/
  | discourageUpgradableTaprootVersion
  /-- `SCRIPT_VERIFY_DISCOURAGE_OP_SUCCESS`, bit 19: `OP_SUCCESSx` fails
  (policy). -/
  | discourageOpSuccess
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_PUBKEYTYPE`, bit 20: unknown tapscript
  key types fail (policy). -/
  | discourageUpgradablePubkeyType
  deriving DecidableEq, Repr

namespace VerifyFlag

/-- Every flag, in bit order. -/
def all : List VerifyFlag :=
  [p2sh, strictEnc, derSig, lowS, nullDummy, sigPushOnly, minimalData, discourageUpgradableNops,
    cleanStack, checkLockTimeVerify, checkSequenceVerify, witness,
    discourageUpgradableWitnessProgram, minimalIf, nullFail, witnessPubkeyType, constScriptcode,
    taproot, discourageUpgradableTaprootVersion, discourageOpSuccess,
    discourageUpgradablePubkeyType]

/-- The flag's bit position in Core's flag word (`interpreter.h:49-144`). -/
def bit : VerifyFlag → Nat
  | p2sh => 0 | strictEnc => 1 | derSig => 2 | lowS => 3 | nullDummy => 4
  | sigPushOnly => 5 | minimalData => 6 | discourageUpgradableNops => 7 | cleanStack => 8
  | checkLockTimeVerify => 9 | checkSequenceVerify => 10 | witness => 11
  | discourageUpgradableWitnessProgram => 12 | minimalIf => 13 | nullFail => 14
  | witnessPubkeyType => 15 | constScriptcode => 16 | taproot => 17
  | discourageUpgradableTaprootVersion => 18 | discourageOpSuccess => 19
  | discourageUpgradablePubkeyType => 20

/-- The flag's name in Core's test data, `SCRIPT_VERIFY_` dropped
(`transaction_tests.cpp:50-72`). -/
def name : VerifyFlag → String
  | p2sh => "P2SH" | strictEnc => "STRICTENC" | derSig => "DERSIG" | lowS => "LOW_S"
  | nullDummy => "NULLDUMMY" | sigPushOnly => "SIGPUSHONLY" | minimalData => "MINIMALDATA"
  | discourageUpgradableNops => "DISCOURAGE_UPGRADABLE_NOPS" | cleanStack => "CLEANSTACK"
  | checkLockTimeVerify => "CHECKLOCKTIMEVERIFY" | checkSequenceVerify => "CHECKSEQUENCEVERIFY"
  | witness => "WITNESS"
  | discourageUpgradableWitnessProgram => "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM"
  | minimalIf => "MINIMALIF" | nullFail => "NULLFAIL" | witnessPubkeyType => "WITNESS_PUBKEYTYPE"
  | constScriptcode => "CONST_SCRIPTCODE" | taproot => "TAPROOT"
  | discourageUpgradableTaprootVersion => "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION"
  | discourageOpSuccess => "DISCOURAGE_OP_SUCCESS"
  | discourageUpgradablePubkeyType => "DISCOURAGE_UPGRADABLE_PUBKEYTYPE"

/-- The flag with a given test-data name, if any. -/
def ofName? (s : String) : Option VerifyFlag := all.find? (·.name == s)

/-- Whether the flag is a soft-fork activation, and so consensus. -/
def isConsensus : VerifyFlag → Bool
  | p2sh | derSig | nullDummy | checkLockTimeVerify | checkSequenceVerify | witness
  | taproot => true
  | _ => false

/-- `VerifyFlag.all` lists every flag. -/
theorem mem_all (f : VerifyFlag) : f ∈ all := by cases f <;> decide

/-- Distinct flags have distinct bit positions. -/
theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [bit] at h)

/-- Every bit position is below 21. -/
theorem bit_lt (f : VerifyFlag) : f.bit < 21 := by cases f <;> decide

/-- `VerifyFlag.all` lists the flags in bit order: the entry at a flag's bit
is that flag. -/
theorem all_getElem?_bit (f : VerifyFlag) : all[f.bit]? = some f := by cases f <;> rfl

/-- A flag's name decodes to that flag. -/
theorem ofName?_name (f : VerifyFlag) : ofName? f.name = some f := by cases f <;> rfl

end VerifyFlag

end BtcLean.Script
