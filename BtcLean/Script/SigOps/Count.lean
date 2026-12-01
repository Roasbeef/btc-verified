import BtcLean.Script.Token

/-!
  # Counting signature operations in a script

  Bitcoin Core bounds the signature checks a block can demand by counting
  signature opcodes in scripts, without executing them. The count is
  `CScript::GetSigOpCount(bool fAccurate)` (`src/script/script.cpp:159-181`,
  Bitcoin Core v28.0): read the script one opcode at a time with
  `GetScriptOp` and add

  * 1 for `OP_CHECKSIG` (`0xac`) and `OP_CHECKSIGVERIFY` (`0xad`);
  * for `OP_CHECKMULTISIG` (`0xae`) and `OP_CHECKMULTISIGVERIFY` (`0xaf`),
    the value `n` of the immediately preceding opcode when the count is
    accurate and that opcode is `OP_1..OP_16`; otherwise
    `MAX_PUBKEYS_PER_MULTISIG`, 20 (`script.h:33`).

  The scan stops at the first opcode that does not parse (a truncated push),
  keeping the count so far. The previous opcode starts as `OP_INVALIDOPCODE`
  (`0xff`), so a leading `OP_CHECKMULTISIG` counts 20. Nothing is executed:
  opcodes in unexecuted branches and after `OP_RETURN` count too.

  `sigOpCountFrom` is Core's loop over raw bytes, reading tokens with
  `Token.read`, the same reader the interpreter uses. `Token.readAll` lists
  the tokens that reader yields before its first failure, and
  `opcodeListSigOps` counts a list of opcodes; `sigOpCount_eq` proves the
  byte scan is the count of exactly those opcodes.

  Checked claims:
  * `sigOpCount_eq`: the count is `opcodeListSigOps` of the opcodes of the
    tokens `Token.readAll` yields before the first failed read.
  * `sigOpCountFrom_of_read_none`: a failed read ends the scan, adding 0.
  * `sigOpCount_le_sigOpcodes`: the count is at most 20 times the number of
    signature opcodes read.
  * `readAll_length_le`, `sigOpCount_le_length`: a script of `n` bytes yields
    at most `n` tokens and counts at most `20 * n`.
  * `sigOpCount_accurate_le`: the accurate count is at most the inaccurate
    one.
  * `sigOpCount_inaccurate_eq`: the inaccurate count is the number of
    `OP_CHECKSIG(VERIFY)` plus 20 times the number of
    `OP_CHECKMULTISIG(VERIFY)` read.
-/

namespace BtcLean.Script

/-- `MAX_PUBKEYS_PER_MULTISIG` (`script.h:33`): the most public keys one
`OP_CHECKMULTISIG` may name, and the count it contributes when no accurate
count is available. -/
def maxPubKeysPerMultiSig : Nat := 20

/-- `OP_INVALIDOPCODE` (`0xff`, `script.h:210`): the "previous opcode" before
the first opcode of a script. -/
def invalidOpcode : UInt8 := 0xff

/-- `OP_CHECKSIG` or `OP_CHECKSIGVERIFY`. -/
def isCheckSigOpcode (op : UInt8) : Bool := op == 0xac || op == 0xad

/-- `OP_CHECKMULTISIG` or `OP_CHECKMULTISIGVERIFY`. -/
def isCheckMultiSigOpcode (op : UInt8) : Bool := op == 0xae || op == 0xaf

/-- One of the four opcodes Core counts: `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`,
`OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY`. -/
def isSigOpcode (op : UInt8) : Bool := isCheckSigOpcode op || isCheckMultiSigOpcode op

/-- The loop body of `GetSigOpCount` (`script.cpp:169-177`): what one opcode
adds, given the opcode before it. -/
def opcodeSigOps (accurate : Bool) (previous op : UInt8) : Nat :=
  if isCheckSigOpcode op then 1
  else if isCheckMultiSigOpcode op then
    if accurate ∧ 0x51 ≤ previous.toNat ∧ previous.toNat ≤ 0x60 then previous.toNat - 0x50
    else maxPubKeysPerMultiSig
  else 0

/-- `GetSigOpCount` from a given previous opcode: read one token, add its
contribution, continue after it; stop with 0 more at the end of the script or
at the first token that fails to read (`script.cpp:164-168`). -/
def sigOpCountFrom (accurate : Bool) (previous : UInt8) : List UInt8 → Nat
  | [] => 0
  | op :: tail =>
    match _h : Token.read op tail with
    | none => 0
    | some (_, rest) => opcodeSigOps accurate previous op + sigOpCountFrom accurate op rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- `CScript::GetSigOpCount(fAccurate)` (`script.cpp:159-181`): the scan from
`OP_INVALIDOPCODE`. -/
def sigOpCount (accurate : Bool) (script : List UInt8) : Nat :=
  sigOpCountFrom accurate invalidOpcode script

/-- The tokens `Token.read` yields from the start of a script, up to the end
of the script or the first token that fails to read. -/
def Token.readAll : List UInt8 → List Token
  | [] => []
  | op :: tail =>
    match _h : Token.read op tail with
    | none => []
    | some (t, rest) => t :: readAll rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- The signature-operation count of a list of opcodes, each counted with the
opcode before it. -/
def opcodeListSigOps (accurate : Bool) (previous : UInt8) : List UInt8 → Nat
  | [] => 0
  | op :: ops => opcodeSigOps accurate previous op + opcodeListSigOps accurate op ops

/-- On a successful read the scan adds the opcode's contribution and
continues after the token, with that opcode as the previous one. -/
theorem sigOpCountFrom_of_read_some {accurate : Bool} {previous op : UInt8}
    {tail rest : List UInt8} {t : Token} (h : Token.read op tail = some (t, rest)) :
    sigOpCountFrom accurate previous (op :: tail) =
      opcodeSigOps accurate previous op + sigOpCountFrom accurate op rest := by
  rw [sigOpCountFrom]
  split <;> simp_all

/-- A token that fails to read ends the scan: nothing after it is counted. -/
theorem sigOpCountFrom_of_read_none {accurate : Bool} {previous op : UInt8}
    {tail : List UInt8} (h : Token.read op tail = none) :
    sigOpCountFrom accurate previous (op :: tail) = 0 := by
  rw [sigOpCountFrom]
  split <;> simp_all

/-- A successful read puts the token first among the tokens read, followed
by the tokens read from the rest. -/
theorem Token.readAll_of_read_some {op : UInt8} {tail rest : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) :
    Token.readAll (op :: tail) = t :: Token.readAll rest := by
  rw [Token.readAll]
  split <;> simp_all

/-- A token that fails to read ends the token list. -/
theorem Token.readAll_of_read_none {op : UInt8} {tail : List UInt8}
    (h : Token.read op tail = none) : Token.readAll (op :: tail) = [] := by
  rw [Token.readAll]
  split <;> simp_all

/-- From any previous opcode, the byte scan equals the count of the opcodes
of the tokens read before the first failure. -/
theorem sigOpCountFrom_eq (accurate : Bool) (previous : UInt8) (script : List UInt8) :
    sigOpCountFrom accurate previous script =
      opcodeListSigOps accurate previous ((Token.readAll script).map Token.opcode) := by
  induction script using Token.readAll.induct generalizing previous with
  | case1 => simp [sigOpCountFrom, Token.readAll, opcodeListSigOps]
  | case2 op tail h =>
    rw [sigOpCountFrom_of_read_none h, Token.readAll_of_read_none h]
    rfl
  | case3 op tail t rest h ih =>
    rw [sigOpCountFrom_of_read_some h, Token.readAll_of_read_some h, ih op]
    have hop := (Token.read_consumes h).1
    simp [opcodeListSigOps, hop]

/-- The count of a script is the count of the opcodes of the tokens
`Token.read` yields from it before its first failure, starting from
`OP_INVALIDOPCODE`. -/
theorem sigOpCount_eq (accurate : Bool) (script : List UInt8) :
    sigOpCount accurate script =
      opcodeListSigOps accurate invalidOpcode ((Token.readAll script).map Token.opcode) :=
  sigOpCountFrom_eq accurate invalidOpcode script

/-- One opcode adds at most 20, and nothing unless it is a signature
opcode. -/
theorem opcodeSigOps_le (accurate : Bool) (previous op : UInt8) :
    opcodeSigOps accurate previous op ≤ 20 * (if isSigOpcode op then 1 else 0) := by
  unfold opcodeSigOps isSigOpcode maxPubKeysPerMultiSig
  split_ifs <;> simp_all
  omega

/-- A list of opcodes counts at most 20 times its number of signature
opcodes. -/
theorem opcodeListSigOps_le (accurate : Bool) (previous : UInt8) (ops : List UInt8) :
    opcodeListSigOps accurate previous ops ≤ 20 * ops.countP isSigOpcode := by
  induction ops generalizing previous with
  | nil => simp [opcodeListSigOps]
  | cons op ops ih =>
    have h1 := opcodeSigOps_le accurate previous op
    have h2 := ih op
    simp only [opcodeListSigOps, List.countP_cons]
    cases hs : isSigOpcode op
    · simp only [hs] at h1 ⊢
      omega
    · simp only [hs] at h1 ⊢
      omega

/-- A script counts at most 20 times the number of signature opcodes among
the tokens read from it. -/
theorem sigOpCount_le_sigOpcodes (accurate : Bool) (script : List UInt8) :
    sigOpCount accurate script ≤
      20 * (Token.readAll script).countP (fun t => isSigOpcode t.opcode) := by
  rw [sigOpCount_eq]
  refine Nat.le_trans (opcodeListSigOps_le _ _ _) ?_
  rw [List.countP_map]
  exact Nat.le_refl _

/-- A script of `n` bytes yields at most `n` tokens. -/
theorem Token.readAll_length_le (script : List UInt8) :
    (Token.readAll script).length ≤ script.length := by
  induction script using Token.readAll.induct with
  | case1 => simp [Token.readAll]
  | case2 op tail h => simp [Token.readAll_of_read_none h]
  | case3 op tail t rest h ih =>
    have := Token.read_progress h
    rw [Token.readAll_of_read_some h]
    simp only [List.length_cons] at this ⊢
    omega

/-- A script of `n` bytes counts at most `20 * n` signature operations. -/
theorem sigOpCount_le_length (accurate : Bool) (script : List UInt8) :
    sigOpCount accurate script ≤ 20 * script.length := by
  refine Nat.le_trans (sigOpCount_le_sigOpcodes accurate script) ?_
  have := Nat.le_trans (List.countP_le_length (p := fun t : Token => isSigOpcode t.opcode))
    (Token.readAll_length_le script)
  omega

/-- An opcode adds no more under the accurate count than under the
inaccurate one. -/
theorem opcodeSigOps_accurate_le (previous op : UInt8) :
    opcodeSigOps true previous op ≤ opcodeSigOps false previous op := by
  unfold opcodeSigOps maxPubKeysPerMultiSig
  split_ifs <;> simp_all
  omega

/-- A list of opcodes counts no more accurately than inaccurately. -/
theorem opcodeListSigOps_accurate_le (previous : UInt8) (ops : List UInt8) :
    opcodeListSigOps true previous ops ≤ opcodeListSigOps false previous ops := by
  induction ops generalizing previous with
  | nil => simp [opcodeListSigOps]
  | cons op ops ih =>
    have := opcodeSigOps_accurate_le previous op
    have := ih op
    simp only [opcodeListSigOps]
    omega

/-- The accurate count of a script is at most its inaccurate count. -/
theorem sigOpCount_accurate_le (script : List UInt8) :
    sigOpCount true script ≤ sigOpCount false script := by
  rw [sigOpCount_eq, sigOpCount_eq]
  exact opcodeListSigOps_accurate_le _ _

/-- Inaccurately, a list of opcodes counts its `OP_CHECKSIG(VERIFY)`s plus 20
per `OP_CHECKMULTISIG(VERIFY)`, whatever precedes them. -/
theorem opcodeListSigOps_inaccurate_eq (previous : UInt8) (ops : List UInt8) :
    opcodeListSigOps false previous ops =
      ops.countP isCheckSigOpcode + 20 * ops.countP isCheckMultiSigOpcode := by
  induction ops generalizing previous with
  | nil => simp [opcodeListSigOps]
  | cons op ops ih =>
    have disjoint : isCheckSigOpcode op = true → isCheckMultiSigOpcode op = false := by
      unfold isCheckSigOpcode isCheckMultiSigOpcode
      intro h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl <;> decide
    simp only [opcodeListSigOps, opcodeSigOps, ih op, List.countP_cons, maxPubKeysPerMultiSig]
    by_cases hs : isCheckSigOpcode op
    · simp [hs, disjoint hs]
      omega
    · by_cases hm : isCheckMultiSigOpcode op
      · simp [hs, hm]
        omega
      · simp [hs, hm]

/-- The inaccurate count of a script is the number of `OP_CHECKSIG` and
`OP_CHECKSIGVERIFY` tokens read from it plus 20 times the number of
`OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` tokens. -/
theorem sigOpCount_inaccurate_eq (script : List UInt8) :
    sigOpCount false script =
      (Token.readAll script).countP (fun t => isCheckSigOpcode t.opcode) +
        20 * (Token.readAll script).countP (fun t => isCheckMultiSigOpcode t.opcode) := by
  rw [sigOpCount_eq, opcodeListSigOps_inaccurate_eq, List.countP_map, List.countP_map]
  rfl

end BtcLean.Script
