import BtcLean.Script.OpSuccess
import BtcLean.Script.Interpreter.Opcode
import BtcLean.Script.Interpreter.SigVersion
import BtcLean.Script.Interpreter.Step
import BtcLean.Script.Interpreter.CoreOpcodeClass
import BtcLean.Script.Interpreter.CoreOpcodeTable

/-!
  # The opcode table against Bitcoin Core's

  `Opcode.ofByte`, `disabledBytes` and `isOpSuccess` were transcribed by hand
  from Bitcoin Core v28.0. `CoreOpcodeTable` is not: it is parsed from Core's
  source by `Tests/ScriptSpend/generate_opcodes.py` (the `opcodetype` enum, the
  `DISABLED_OPCODE` test, `IsOpSuccess`, and the `case` labels of the
  `EvalScript` switch). This module compares the two on every one of the 256
  bytes, each theorem by `decide +kernel` over `n < 256`.

  The byte-to-name relation is a set of allowed Core names per `Opcode`
  (`coreNames`): constructors that stand for several bytes (`pushData`,
  `upgradableNop`, `disabled`, `invalid`) allow each of their names.

  A byte's class (`CoreOpcodeClass`) is decided by priority: a push, then (in
  tapscript only) `OP_SUCCESS`, then disabled, then a case label, then
  `BAD_OPCODE`. The priority is only needed where Core's own tables overlap,
  and `coreTables_exclusive` shows they overlap in one way only: an
  `OP_SUCCESS` byte may also be disabled or case-less. `OP_CHECKSIGADD`
  (`0xba`) has a case label and is classed with the case labels in every
  version: before tapscript the case itself fails with `BAD_OPCODE`
  (`interpreter.cpp:1083-1086`).

  Checked claims:
  * `ofByte_names`: for every byte, the names Core's enum gives it are among
    those `coreNames` allows for `Opcode.ofByte`.
  * `mem_disabledBytes_iff_core`, `ofByte_isDisabled_iff_core`: the Lean
    disabled set equals Core's `disabled` table.
  * `isOpSuccess_eq_core`: `isOpSuccess` equals the table evaluated from
    `IsOpSuccess`.
  * `coreTables_exclusive`: push, case-labelled and disabled bytes are
    pairwise disjoint, and `OP_SUCCESS` bytes are neither pushes nor case
    labels.
  * `execute_invalid`, `conditional_verIf`, `dispatch_verIf_skipped`,
    `dispatch_disabled`: the interpreter step function gives the errors
    `dispatchClass` records: `invalid` and `verIf` fail with `badOpcode` (`verIf`
    even in an unexecuted branch), and a disabled opcode with `disabledOpcode`.
  * `ofByte_class_preTapscript`, `ofByte_class_tapscript`: the class the
    interpreter's dispatch gives each byte equals the class computed from
    Core's tables, in legacy and witness v0 scripts and in tapscript.
-/

namespace BtcLean.Script.Interpreter.CoreOpcode

open BtcLean.Script BtcLean.Script.Interpreter CoreOpcodeTable

/-- The names Core's enum may give a byte that `Opcode.ofByte` maps to the
opcode, one alias list per byte that maps to it. -/
def coreNames : Opcode → List (List String)
  | .pushData => [["OP_0", "OP_FALSE"], [], ["OP_PUSHDATA1"], ["OP_PUSHDATA2"],
      ["OP_PUSHDATA4"]]
  | .pushNumber n =>
    match n with
    | -1 => [["OP_1NEGATE"]]
    | 1 => [["OP_1", "OP_TRUE"]]
    | 2 => [["OP_2"]] | 3 => [["OP_3"]] | 4 => [["OP_4"]] | 5 => [["OP_5"]]
    | 6 => [["OP_6"]] | 7 => [["OP_7"]] | 8 => [["OP_8"]] | 9 => [["OP_9"]]
    | 10 => [["OP_10"]] | 11 => [["OP_11"]] | 12 => [["OP_12"]] | 13 => [["OP_13"]]
    | 14 => [["OP_14"]] | 15 => [["OP_15"]] | 16 => [["OP_16"]]
    | _ => []
  | .invalid => [["OP_RESERVED"], ["OP_VER"], ["OP_RESERVED1"], ["OP_RESERVED2"], [],
      ["OP_INVALIDOPCODE"]]
  | .nop => [["OP_NOP"]]
  | .upgradableNop => [["OP_NOP1"], ["OP_NOP4"], ["OP_NOP5"], ["OP_NOP6"], ["OP_NOP7"],
      ["OP_NOP8"], ["OP_NOP9"], ["OP_NOP10"]]
  | .checkLockTimeVerify => [["OP_CHECKLOCKTIMEVERIFY", "OP_NOP2"]]
  | .checkSequenceVerify => [["OP_CHECKSEQUENCEVERIFY", "OP_NOP3"]]
  | .opIf false => [["OP_IF"]]
  | .opIf true => [["OP_NOTIF"]]
  | .verIf => [["OP_VERIF"], ["OP_VERNOTIF"]]
  | .opElse => [["OP_ELSE"]]
  | .endIf => [["OP_ENDIF"]]
  | .verify => [["OP_VERIFY"]]
  | .opReturn => [["OP_RETURN"]]
  | .toAltStack => [["OP_TOALTSTACK"]]
  | .fromAltStack => [["OP_FROMALTSTACK"]]
  | .twoDrop => [["OP_2DROP"]]
  | .twoDup => [["OP_2DUP"]]
  | .threeDup => [["OP_3DUP"]]
  | .twoOver => [["OP_2OVER"]]
  | .twoRot => [["OP_2ROT"]]
  | .twoSwap => [["OP_2SWAP"]]
  | .ifDup => [["OP_IFDUP"]]
  | .depth => [["OP_DEPTH"]]
  | .drop => [["OP_DROP"]]
  | .dup => [["OP_DUP"]]
  | .nip => [["OP_NIP"]]
  | .over => [["OP_OVER"]]
  | .pick => [["OP_PICK"]]
  | .roll => [["OP_ROLL"]]
  | .rot => [["OP_ROT"]]
  | .swap => [["OP_SWAP"]]
  | .tuck => [["OP_TUCK"]]
  | .disabled => [["OP_CAT"], ["OP_SUBSTR"], ["OP_LEFT"], ["OP_RIGHT"], ["OP_INVERT"],
      ["OP_AND"], ["OP_OR"], ["OP_XOR"], ["OP_2MUL"], ["OP_2DIV"], ["OP_MUL"], ["OP_DIV"],
      ["OP_MOD"], ["OP_LSHIFT"], ["OP_RSHIFT"]]
  | .size => [["OP_SIZE"]]
  | .equal false => [["OP_EQUAL"]]
  | .equal true => [["OP_EQUALVERIFY"]]
  | .oneAdd => [["OP_1ADD"]]
  | .oneSub => [["OP_1SUB"]]
  | .negate => [["OP_NEGATE"]]
  | .abs => [["OP_ABS"]]
  | .not => [["OP_NOT"]]
  | .zeroNotEqual => [["OP_0NOTEQUAL"]]
  | .add => [["OP_ADD"]]
  | .sub => [["OP_SUB"]]
  | .boolAnd => [["OP_BOOLAND"]]
  | .boolOr => [["OP_BOOLOR"]]
  | .numEqual false => [["OP_NUMEQUAL"]]
  | .numEqual true => [["OP_NUMEQUALVERIFY"]]
  | .numNotEqual => [["OP_NUMNOTEQUAL"]]
  | .lessThan => [["OP_LESSTHAN"]]
  | .greaterThan => [["OP_GREATERTHAN"]]
  | .lessThanOrEqual => [["OP_LESSTHANOREQUAL"]]
  | .greaterThanOrEqual => [["OP_GREATERTHANOREQUAL"]]
  | .min => [["OP_MIN"]]
  | .max => [["OP_MAX"]]
  | .within => [["OP_WITHIN"]]
  | .ripemd160 => [["OP_RIPEMD160"]]
  | .sha1 => [["OP_SHA1"]]
  | .sha256 => [["OP_SHA256"]]
  | .hash160 => [["OP_HASH160"]]
  | .hash256 => [["OP_HASH256"]]
  | .codeSeparator => [["OP_CODESEPARATOR"]]
  | .checkSig false => [["OP_CHECKSIG"]]
  | .checkSig true => [["OP_CHECKSIGVERIFY"]]
  | .checkMultiSig false => [["OP_CHECKMULTISIG"]]
  | .checkMultiSig true => [["OP_CHECKMULTISIGVERIFY"]]
  | .checkSigAdd => [["OP_CHECKSIGADD"]]

/-- The class the interpreter's dispatch gives an opcode meaning: pushes push,
`invalid` and `verIf` fail with `badOpcode` (`Step.execute`, `Step.conditional`),
`disabled` fails with `disabledOpcode` (`Step.dispatch`), and every other
meaning has a behaviour of its own, as a `case` label does in Core. -/
def dispatchClass : Opcode → CoreOpcodeClass
  | .pushData => .push
  | .invalid | .verIf => .badOpcode
  | .disabled => .disabled
  | _ => .caseLabel

/-- The class of a byte computed from Core's tables alone, by priority: a
push, then `OP_SUCCESS` (tapscript only), then disabled, then a case label,
then `BAD_OPCODE`. -/
def coreClass (sigVersion : SigVersion) (n : Nat) : CoreOpcodeClass :=
  if n ≤ pushDataMax then .push
  else if !sigVersion.isPreTapscript && opSuccess.getD n false then .opSuccess
  else if disabled.getD n false then .disabled
  else if hasCase.getD n false then .caseLabel
  else .badOpcode

/-- Executing an `invalid` opcode fails with `badOpcode`, the class
`dispatchClass` gives it. -/
theorem execute_invalid (ctx : Context) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) :
    execute ctx data nextByte .invalid s = .error .badOpcode := rfl

/-- The conditional handling of `verIf` fails with `badOpcode` whether or not
the branch is executing, matching Core's `OP_VERIF` and `OP_VERNOTIF`, which
fail even in an unexecuted branch. -/
theorem conditional_verIf (ctx : Context) (executing : Bool) (s : ExecState) :
    conditional ctx .verIf executing s = .error .badOpcode := rfl

/-- A token whose opcode is `verIf` and which passes the push-size and
opcode-count checks fails with `badOpcode` in an unexecuted branch. -/
theorem dispatch_verIf_skipped (ctx : Context) (token : Token) (nextByte : Nat)
    (s s' : ExecState) (hsize : ¬ 520 < token.data.length)
    (hcount : countOpcode ctx token.opcode s = .ok s')
    (hop : Opcode.ofByte token.opcode = .verIf) (hskip : false ∈ s'.conditions) :
    dispatch ctx token nextByte s = .error .badOpcode := by
  simp [dispatch, hsize, hcount, hop, hskip, Opcode.isDisabled, Opcode.isConditional,
    conditional, Bind.bind, Except.bind]

/-- A token whose opcode is disabled and which passes the push-size and
opcode-count checks fails with `disabledOpcode`, whether or not the branch is
executing. -/
theorem dispatch_disabled (ctx : Context) (token : Token) (nextByte : Nat)
    (s s' : ExecState) (hsize : ¬ 520 < token.data.length)
    (hcount : countOpcode ctx token.opcode s = .ok s')
    (hdis : (Opcode.ofByte token.opcode).isDisabled = true) :
    dispatch ctx token nextByte s = .error .disabledOpcode := by
  simp [dispatch, hsize, hcount, hdis, Bind.bind, Except.bind]

/-- Each of Core's four tables has one entry per byte. -/
theorem tables_length :
    names.length = 256 ∧ opSuccess.length = 256 ∧ disabled.length = 256 ∧
      hasCase.length = 256 := by
  decide +kernel

private theorem ofByte_names_table :
    ∀ n < 256, names.getD n [] ∈ coreNames (Opcode.ofByte (UInt8.ofNat n)) := by
  decide +kernel

/-- Every name Core's enum gives a byte is one of the names allowed for the
opcode `Opcode.ofByte` assigns that byte; unnamed bytes map to a push or an
invalid opcode. -/
theorem ofByte_names (byte : UInt8) :
    names.getD byte.toNat [] ∈ coreNames (Opcode.ofByte byte) := by
  have h := ofByte_names_table byte.toNat byte.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

private theorem disabledBytes_table :
    ∀ n < 256, decide (n ∈ Opcode.disabledBytes) = disabled.getD n false := by
  decide +kernel

/-- A byte is in the Lean list of disabled bytes exactly when Core's
`DISABLED_OPCODE` test names it. -/
theorem mem_disabledBytes_iff_core (byte : UInt8) :
    byte.toNat ∈ Opcode.disabledBytes ↔ disabled.getD byte.toNat false = true := by
  rw [← disabledBytes_table byte.toNat byte.toNat_lt]
  simp

/-- The bytes the interpreter treats as disabled are exactly those Core's
`DISABLED_OPCODE` test names. -/
theorem ofByte_isDisabled_iff_core (byte : UInt8) :
    (Opcode.ofByte byte).isDisabled = true ↔ disabled.getD byte.toNat false = true := by
  rw [Opcode.ofByte_isDisabled, mem_disabledBytes_iff_core]

private theorem isOpSuccess_table :
    ∀ n < 256, isOpSuccess (UInt8.ofNat n) = opSuccess.getD n false := by
  decide +kernel

/-- `isOpSuccess` agrees at every byte with Core's `IsOpSuccess`, evaluated
from its source. -/
theorem isOpSuccess_eq_core (byte : UInt8) :
    isOpSuccess byte = opSuccess.getD byte.toNat false := by
  have h := isOpSuccess_table byte.toNat byte.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

/-- In Core's tables the push bytes (`<= OP_PUSHDATA4`) have no case label, are
not disabled and are not `OP_SUCCESS`; a byte with a case label is neither
disabled nor `OP_SUCCESS`. The one overlap left is `OP_SUCCESS` with disabled
or case-less bytes, which tapscript resolves in favour of `OP_SUCCESS`. -/
theorem coreTables_exclusive :
    ∀ n < 256,
      (n ≤ pushDataMax → hasCase.getD n false = false ∧ disabled.getD n false = false ∧
        opSuccess.getD n false = false) ∧
      (hasCase.getD n false = true →
        disabled.getD n false = false ∧ opSuccess.getD n false = false) := by
  decide +kernel

private theorem class_preTapscript_table :
    ∀ n < 256, dispatchClass (Opcode.ofByte (UInt8.ofNat n)) = coreClass .base n := by
  decide +kernel

private theorem class_tapscript_table :
    ∀ n < 256,
      (if isOpSuccess (UInt8.ofNat n) then CoreOpcodeClass.opSuccess
        else dispatchClass (Opcode.ofByte (UInt8.ofNat n))) = coreClass .tapscript n := by
  decide +kernel

/-- In legacy and witness v0 scripts, the class the interpreter's dispatch
gives a byte (push, case-labelled, disabled, or `BAD_OPCODE`) is the class
computed from Core's tables: a push, else disabled, else a case label, else
`BAD_OPCODE`. -/
theorem ofByte_class_preTapscript (sigVersion : SigVersion)
    (h : sigVersion.isPreTapscript = true) (byte : UInt8) :
    dispatchClass (Opcode.ofByte byte) = coreClass sigVersion byte.toNat := by
  have t := class_preTapscript_table byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat] at t
  have : coreClass sigVersion byte.toNat = coreClass .base byte.toNat := by
    cases sigVersion <;> simp_all [coreClass, SigVersion.isPreTapscript]
  rw [this, ← t]

/-- In tapscript, a byte the `OP_SUCCESS` pre-scan stops at is `opSuccess`;
every other byte has the class the interpreter's dispatch gives it, and that is
the class computed from Core's tables: a push, else `OP_SUCCESS`, else
disabled, else a case label, else `BAD_OPCODE`. -/
theorem ofByte_class_tapscript (byte : UInt8) :
    (if isOpSuccess byte then CoreOpcodeClass.opSuccess
      else dispatchClass (Opcode.ofByte byte)) = coreClass .tapscript byte.toNat := by
  have t := class_tapscript_table byte.toNat byte.toNat_lt
  rwa [UInt8.ofNat_toNat] at t

end BtcLean.Script.Interpreter.CoreOpcode
