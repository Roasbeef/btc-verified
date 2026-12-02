/-!
  # Script evaluation errors

  The ways one execution of the interpreter core can fail. The constructors
  follow Bitcoin Core's `ScriptError` names (`src/script/script_error.h`,
  v28.0) for the errors `EvalScript` can raise, so that refinement proofs
  against other engines can compare error classes as well as verdicts. The
  constructors up to `tapscriptCheckMultiSig` are the errors `EvalScript`
  can raise with every policy flag off (the consensus interpreter `eval`
  raises only these); the ones after it are raised only under a policy flag
  (`evalWith`). The three Schnorr constructors are the codes Core's
  `CheckSchnorrSignature` sets; the interpreter passes on whichever one its
  signature checker reports.
-/

namespace BtcLean.Script

/-- The reason a script execution failed. -/
inductive ScriptError where
  /-- A legacy or witness v0 script longer than 10,000 bytes
  (`SCRIPT_ERR_SCRIPT_SIZE`). -/
  | scriptSize
  /-- A push of more than 520 bytes (`SCRIPT_ERR_PUSH_SIZE`). -/
  | pushSize
  /-- More than 201 non-push opcodes, counting the keys of each executed
  `OP_CHECKMULTISIG` (`SCRIPT_ERR_OP_COUNT`). -/
  | opCount
  /-- More than 1,000 elements on the stack and altstack together
  (`SCRIPT_ERR_STACK_SIZE`). -/
  | stackSize
  /-- A truncated push, an undefined or reserved opcode, `OP_VERIF` or
  `OP_VERNOTIF` anywhere, or `OP_CHECKSIGADD` outside tapscript
  (`SCRIPT_ERR_BAD_OPCODE`). -/
  | badOpcode
  /-- One of the fifteen opcodes disabled in 2010 (CVE-2010-5137), even in an
  unexecuted branch (`SCRIPT_ERR_DISABLED_OPCODE`). -/
  | disabledOpcode
  /-- Too few stack elements for an opcode, or an out-of-range `OP_PICK`/
  `OP_ROLL` index (`SCRIPT_ERR_INVALID_STACK_OPERATION`). -/
  | invalidStackOperation
  /-- `OP_FROMALTSTACK` on an empty altstack
  (`SCRIPT_ERR_INVALID_ALTSTACK_OPERATION`). -/
  | invalidAltstackOperation
  /-- `OP_IF`/`OP_NOTIF` with an empty stack, `OP_ELSE`/`OP_ENDIF` outside a
  conditional, or a conditional left open at the end of the script
  (`SCRIPT_ERR_UNBALANCED_CONDITIONAL`). -/
  | unbalancedConditional
  /-- An executed `OP_RETURN` (`SCRIPT_ERR_OP_RETURN`). -/
  | opReturn
  /-- `OP_VERIFY` on a false value (`SCRIPT_ERR_VERIFY`). -/
  | verify
  /-- `OP_EQUALVERIFY` on unequal values (`SCRIPT_ERR_EQUALVERIFY`). -/
  | equalVerify
  /-- `OP_NUMEQUALVERIFY` on unequal numbers (`SCRIPT_ERR_NUMEQUALVERIFY`). -/
  | numEqualVerify
  /-- `OP_CHECKSIGVERIFY` on a failed check (`SCRIPT_ERR_CHECKSIGVERIFY`). -/
  | checkSigVerify
  /-- `OP_CHECKMULTISIGVERIFY` on a failed check
  (`SCRIPT_ERR_CHECKMULTISIGVERIFY`). -/
  | checkMultiSigVerify
  /-- A numeric operand longer than its limit (4 bytes, or 5 for the
  lock-time opcodes). Core raises `scriptnum_error`, catches it at the end of
  `EvalScript` and reports `SCRIPT_ERR_UNKNOWN_ERROR`
  (`interpreter.cpp:1225-1228`). -/
  | invalidNumber
  /-- A negative `OP_CHECKLOCKTIMEVERIFY`/`OP_CHECKSEQUENCEVERIFY` operand
  (`SCRIPT_ERR_NEGATIVE_LOCKTIME`). -/
  | negativeLockTime
  /-- The transaction does not satisfy the lock-time or sequence operand
  (`SCRIPT_ERR_UNSATISFIED_LOCKTIME`). -/
  | unsatisfiedLockTime
  /-- An `OP_CHECKMULTISIG` key count outside `0..20`
  (`SCRIPT_ERR_PUBKEY_COUNT`). -/
  | pubkeyCount
  /-- An `OP_CHECKMULTISIG` signature count outside `0..keys`
  (`SCRIPT_ERR_SIG_COUNT`). -/
  | sigCount
  /-- A non-empty ECDSA signature that is not strict DER under BIP66 (or under
  the policy flags STRICTENC and LOW_S, which imply the check)
  (`SCRIPT_ERR_SIG_DER`). -/
  | sigDer
  /-- A non-empty `OP_CHECKMULTISIG` dummy under BIP147
  (`SCRIPT_ERR_SIG_NULLDUMMY`). -/
  | sigNullDummy
  /-- An empty public key in a tapscript signature opcode; under STRICTENC
  also a legacy or witness v0 key that is neither 33 bytes starting `02`/`03`
  nor 65 bytes starting `04` (`SCRIPT_ERR_PUBKEYTYPE`). -/
  | pubkeyType
  /-- A non-empty tapscript signature for a 32-byte key that is neither 64
  nor 65 bytes (`SCRIPT_ERR_SCHNORR_SIG_SIZE`). The signature checker
  reports it. -/
  | schnorrSigSize
  /-- A non-empty tapscript signature for a 32-byte key with an explicit
  `0x00` hash type, or a hash type for which BIP341 defines no message
  (`SCRIPT_ERR_SCHNORR_SIG_HASHTYPE`). The signature checker reports it. -/
  | schnorrSigHashType
  /-- A non-empty tapscript signature for a 32-byte key that does not verify
  (`SCRIPT_ERR_SCHNORR_SIG`). The signature checker reports it. -/
  | schnorrSig
  /-- The tapscript signature-operation budget went negative
  (`SCRIPT_ERR_TAPSCRIPT_VALIDATION_WEIGHT`). -/
  | tapscriptValidationWeight
  /-- A tapscript `OP_IF`/`OP_NOTIF` argument other than empty or `0x01`
  (`SCRIPT_ERR_TAPSCRIPT_MINIMALIF`). -/
  | tapscriptMinimalIf
  /-- `OP_CHECKMULTISIG` or `OP_CHECKMULTISIGVERIFY` executed in tapscript
  (`SCRIPT_ERR_TAPSCRIPT_CHECKMULTISIG`). -/
  | tapscriptCheckMultiSig
  /-- MINIMALDATA: an executed push that is not the minimal push of its data
  (`SCRIPT_ERR_MINIMALDATA`). A non-minimal numeric operand is
  `invalidNumber`, as in Core. -/
  | minimalData
  /-- DISCOURAGE_UPGRADABLE_NOPS: an executed `OP_NOP1` or `OP_NOP4..10`
  (`SCRIPT_ERR_DISCOURAGE_UPGRADABLE_NOPS`). -/
  | discourageUpgradableNops
  /-- MINIMALIF: a witness v0 `OP_IF`/`OP_NOTIF` argument other than empty or
  `0x01` (`SCRIPT_ERR_MINIMALIF`). -/
  | minimalIf
  /-- LOW_S: a DER signature whose `S` is above half the group order
  (`SCRIPT_ERR_SIG_HIGH_S`). -/
  | sigHighS
  /-- STRICTENC: a signature whose hash type, without `ANYONECANPAY`, is not
  `ALL`, `NONE` or `SINGLE` (`SCRIPT_ERR_SIG_HASHTYPE`). -/
  | sigHashType
  /-- WITNESS_PUBKEYTYPE: a witness v0 signature check on a key that is not
  compressed (`SCRIPT_ERR_WITNESS_PUBKEYTYPE`). -/
  | witnessPubkeyType
  /-- NULLFAIL: a failed signature check with a non-empty signature
  (`SCRIPT_ERR_SIG_NULLFAIL`). -/
  | sigNullFail
  /-- CONST_SCRIPTCODE: `OP_CODESEPARATOR` in a legacy script, even unexecuted
  (`SCRIPT_ERR_OP_CODESEPARATOR`). -/
  | opCodeSeparator
  /-- CONST_SCRIPTCODE: a legacy signature check whose signature push occurs in
  the script code (`SCRIPT_ERR_SIG_FINDANDDELETE`). -/
  | sigFindAndDelete
  /-- DISCOURAGE_UPGRADABLE_PUBKEYTYPE: a tapscript signature check on a
  non-empty key that is not 32 bytes
  (`SCRIPT_ERR_DISCOURAGE_UPGRADABLE_PUBKEYTYPE`). -/
  | discourageUpgradablePubkeyType
  deriving DecidableEq, Repr

end BtcLean.Script
