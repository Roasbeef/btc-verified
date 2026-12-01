import BtcLean.Script.Interpreter.ScriptError

/-!
  # Spend verification errors

  The ways Bitcoin Core's `VerifyScript` (`src/script/interpreter.cpp:1958-2076`,
  v28.0) and the witness spend modes it calls can fail. The constructors up
  to `schnorrSig` are the failures possible with every policy flag off (the
  consensus rule `verifyScript` raises only these; `sigPushOnly` and
  `cleanStack` also arise under their policy flags); the three
  `discourage…` constructors after them are raised only under their policy
  flag (`verifyScriptWith`). A failure inside one script execution carries
  the interpreter's own `ScriptError`; every other constructor is a spend-level code, named
  after Core's `ScriptError` (`src/script/script_error.h`). The verdict is
  all that consensus reads; the names exist so that tests and refinement
  proofs can compare failure classes too.
-/

namespace BtcLean.Script

/-- The reason a spend failed to verify. -/
inductive SpendError where
  /-- One script execution failed (`EvalScript` returned false). -/
  | script (error : ScriptError)
  /-- The final stack is empty or its top element is false
  (`SCRIPT_ERR_EVAL_FALSE`). -/
  | evalFalse
  /-- A P2SH scriptSig, or under SIGPUSHONLY any scriptSig, contains a non-push
  opcode (`SCRIPT_ERR_SIG_PUSHONLY`). -/
  | sigPushOnly
  /-- A native witness program is spent with a non-empty scriptSig
  (`SCRIPT_ERR_WITNESS_MALLEATED`). -/
  | witnessMalleated
  /-- A P2SH-wrapped witness program is spent with a scriptSig other than the
  single push of the redeem script (`SCRIPT_ERR_WITNESS_MALLEATED_P2SH`). -/
  | witnessMalleatedP2sh
  /-- A witness is present on an input that spends no witness program
  (`SCRIPT_ERR_WITNESS_UNEXPECTED`). -/
  | witnessUnexpected
  /-- A version 0 witness program that is neither 20 nor 32 bytes
  (`SCRIPT_ERR_WITNESS_PROGRAM_WRONG_LENGTH`). -/
  | witnessProgramWrongLength
  /-- A P2WSH or Taproot spend with an empty witness
  (`SCRIPT_ERR_WITNESS_PROGRAM_WITNESS_EMPTY`). -/
  | witnessProgramWitnessEmpty
  /-- The witness does not match the program: a P2WSH script whose SHA-256 is
  not the program, a P2WPKH witness of other than two elements, or a Taproot
  script path whose commitment does not verify
  (`SCRIPT_ERR_WITNESS_PROGRAM_MISMATCH`). -/
  | witnessProgramMismatch
  /-- A witness script left other than exactly one element; under CLEANSTACK
  also any other spend whose final stack is not exactly one element
  (`SCRIPT_ERR_CLEANSTACK`). -/
  | cleanStack
  /-- A Taproot control block whose length is not `33 + 32m` with `m ≤ 128`
  (`SCRIPT_ERR_TAPROOT_WRONG_CONTROL_SIZE`). -/
  | taprootWrongControlSize
  /-- A key-path Schnorr signature that is neither 64 nor 65 bytes
  (`SCRIPT_ERR_SCHNORR_SIG_SIZE`). -/
  | schnorrSigSize
  /-- A key-path Schnorr signature with an explicit `0x00` hash type, or a
  hash type for which BIP341 defines no message
  (`SCRIPT_ERR_SCHNORR_SIG_HASHTYPE`). -/
  | schnorrSigHashType
  /-- A key-path Schnorr signature that does not verify
  (`SCRIPT_ERR_SCHNORR_SIG`). -/
  | schnorrSig
  /-- DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM: a witness program of an unknown
  version or length (pay-to-anchor excepted)
  (`SCRIPT_ERR_DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM`). -/
  | discourageUpgradableWitnessProgram
  /-- DISCOURAGE_UPGRADABLE_TAPROOT_VERSION: a Taproot script path with an
  unknown leaf version (`SCRIPT_ERR_DISCOURAGE_UPGRADABLE_TAPROOT_VERSION`). -/
  | discourageUpgradableTaprootVersion
  /-- DISCOURAGE_OP_SUCCESS: a tapscript leaf containing an `OP_SUCCESSx`
  (`SCRIPT_ERR_DISCOURAGE_OP_SUCCESS`). -/
  | discourageOpSuccess
  deriving DecidableEq, Repr

end BtcLean.Script
