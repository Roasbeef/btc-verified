import BtcLean.Script.Spend.VerifyScript

/-!
  # Properties of spend verification

  Checked claims:
  * `verifyLegacy_eq_ok_iff`: the plain rule accepts exactly when the
    scriptSig runs on an empty stack, the scriptPubKey runs on its result,
    and the final top element is true.
  * `verifyScript_none`, `verifyScript_none_witness`: with every flag off
    the verdict is the plain scriptSig-then-scriptPubKey rule, and so does
    not depend on the witness.
  * `verifyWitnessProgram_v0_wrongLength`, `verifyScript_v0_wrongLength`: a
    version 0 program that is neither 20 nor 32 bytes fails, and under
    WITNESS no spend of such a scriptPubKey verifies.
  * `verifyWitnessProgram_upgradable`, `verifyWitnessProgram_taproot_off`:
    every version other than 0, except a 32-byte non-P2SH version 1 program,
    succeeds whatever the witness; so does the latter with TAPROOT off.
  * `eval_witnessProgramScript`: a scriptPubKey `OP_n <program>` leaves the
    program on top of the number `n` (with the helpers `read_directPush`
    and `Opcode.ofByte_of_smallNumber`).
  * `verifyScript_upgradable`: under WITNESS, a native witness program of
    version 1 to 16 that is not an active Taproot output is spent by an
    empty scriptSig with any witness, provided the program bytes are true as
    a stack element (Core's scriptPubKey truth check still applies).
  * `verifyWitnessProgram_keyPath_eq_ok_iff`: a Taproot key-path spend
    verifies exactly when the signature's hash-type rule gives a hash type
    and body, the BIP341 signature hash (with the annex, no extension) is
    defined, and `Schnorr.verify` of the output key accepts the body on it.
  * `verifyWitnessProgram_opSuccess`: a Taproot script-path spend of a leaf
    of version `0xc0` whose pre-scan finds an `OP_SUCCESSx` verifies for
    every witness that passes the commitment check
    (`Taproot.ControlBlock.parse_leafVersion`: the leaf version is the first
    control byte with its parity bit cleared).
  * `verifyScript_eq_verifyTaproot`: under WITNESS and TAPROOT, spending a
    scriptPubKey `OP_1 <32-byte key>` whose key is true as a stack element
    with an empty scriptSig is `verifyTaproot` on the witness and key.
  * `verifyScript_eq_of_body_eq`: the verdict depends on the spending
    transaction only through its witness-free body.
-/

namespace BtcLean.Script

open Interpreter Secp256k1

/-! ## Every flag off -/

/-- The plain rule accepts exactly when the scriptSig succeeds on the empty
stack, the scriptPubKey succeeds on the resulting stack, and the top of the
final stack is true. -/
theorem verifyLegacy_eq_ok_iff (flags : Flags) (checker : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    verifyLegacy flags checker scriptSig scriptPubKey = .ok () ↔
      ∃ stack top rest, eval flags .base checker 0 scriptSig [] = .ok stack ∧
        eval flags .base checker 0 scriptPubKey stack = .ok (top :: rest) ∧
        castToBool top = true := by
  unfold verifyLegacy verifyLegacyStacks
  split
  · rename_i e h; simp [h, Except.map]
  · rename_i stack h
    split
    · rename_i e h'; simp [h, h', Except.map]
    · rename_i h'; simp [h, h', Except.map]
    · rename_i top rest h'
      by_cases ht : castToBool top <;> simp [h, h', ht, Except.map]

/-- With every flag off, `VerifyScript` is the plain scriptSig-then-scriptPubKey
rule under the transaction checker. -/
theorem verifyScript_none (ctx : SpendContext) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) :
    verifyScript Flags.none ctx scriptSig scriptPubKey witness =
      verifyLegacy Flags.none (ctx.signatureChecker none none) scriptSig scriptPubKey := by
  unfold verifyScript verifyLegacy
  cases verifyLegacyStacks Flags.none (ctx.signatureChecker none none) scriptSig scriptPubKey <;>
    simp [Flags.none, bind, Except.bind, Except.map]

/-- With every flag off, the verdict does not depend on the witness. -/
theorem verifyScript_none_witness (ctx : SpendContext) (scriptSig scriptPubKey : List UInt8)
    (witness witness' : List (List UInt8)) :
    verifyScript Flags.none ctx scriptSig scriptPubKey witness =
      verifyScript Flags.none ctx scriptSig scriptPubKey witness' := by
  rw [verifyScript_none, verifyScript_none]

/-! ## Version 0 program lengths -/

/-- A version 0 witness program that is neither 20 nor 32 bytes fails with
`witnessProgramWrongLength`, whatever the witness. -/
theorem verifyWitnessProgram_v0_wrongLength (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) {program : List UInt8} (isP2sh : Bool)
    (h20 : program.length ≠ 20) (h32 : program.length ≠ 32) :
    verifyWitnessProgram flags ctx witness 0 program isP2sh =
      .error .witnessProgramWrongLength := by
  simp [verifyWitnessProgram, h20, h32]

/-- Under WITNESS, no spend of a scriptPubKey that is a version 0 witness
program of a length other than 20 or 32 bytes verifies. -/
theorem verifyScript_v0_wrongLength {flags : Flags} (hwitness : flags.witness = true)
    (ctx : SpendContext) (scriptSig : List UInt8) {scriptPubKey program : List UInt8}
    (witness : List (List UInt8)) (hprogram : witnessProgram? scriptPubKey = some (0, program))
    (h20 : program.length ≠ 20) (h32 : program.length ≠ 32) :
    verifyScript flags ctx scriptSig scriptPubKey witness ≠ .ok () := by
  unfold verifyScript
  cases verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig scriptPubKey with
  | error e => simp [bind, Except.bind]
  | ok stack =>
    by_cases hsig : scriptSig = [] <;>
      simp [bind, Except.bind, hwitness, hprogram, hsig, Except.map,
        verifyWitnessProgram_v0_wrongLength _ _ _ _ h20 h32]

/-! ## Upgradable witness programs -/

/-- A witness program of any version other than 0 succeeds, whatever the
witness, unless it is a 32-byte version 1 program outside P2SH (Taproot). -/
theorem verifyWitnessProgram_upgradable (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) {version : Nat} {program : List UInt8} {isP2sh : Bool}
    (h0 : version ≠ 0) (hTaproot : ¬ (version = 1 ∧ program.length = 32 ∧ isP2sh = false)) :
    verifyWitnessProgram flags ctx witness version program isP2sh = .ok () := by
  unfold verifyWitnessProgram
  rw [ite_eq_right h0, ite_eq_right hTaproot]

/-- With TAPROOT off, a 32-byte version 1 program outside P2SH succeeds,
whatever the witness. -/
theorem verifyWitnessProgram_taproot_off {flags : Flags} (htaproot : flags.taproot = false)
    (ctx : SpendContext) (witness : List (List UInt8)) {program : List UInt8}
    (hlen : program.length = 32) :
    verifyWitnessProgram flags ctx witness 1 program false = .ok () := by
  simp [verifyWitnessProgram, hlen, htaproot]

/-- A direct push of at most 75 bytes reads as one token holding the bytes,
with nothing after it. -/
theorem read_directPush {data : List UInt8} (hdata : data.length ≤ 75) :
    Token.read (UInt8.ofNat data.length) data = some (⟨UInt8.ofNat data.length, data⟩, []) := by
  have hop : (UInt8.ofNat data.length).toNat = data.length := by
    simp; omega
  have hfield : Token.lengthFieldSize (UInt8.ofNat data.length) = 0 := by
    have ne (x : UInt8) (hx : 75 < x.toNat) : UInt8.ofNat data.length ≠ x := by
      intro h; rw [← h, hop] at hx; omega
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
      ne 0x4e (by decide)]
  obtain ⟨v, hv⟩ := Serialize.decodeBitVecLE_of_le_length
    (Token.lengthFieldSize (UInt8.ofNat data.length)) data (by rw [hfield]; omega)
  unfold Token.read
  rw [hv]
  simp [hfield, Token.directPushLength, hop, hdata]

/-- A small-number opcode `OP_1 … OP_16` (bytes `0x51 … 0x60`) pushes its
byte minus `0x50`. -/
theorem Opcode.ofByte_of_smallNumber {op : UInt8} (hlo : 0x51 ≤ op.toNat) (hhi : op.toNat ≤ 0x60) :
    Opcode.ofByte op = .pushNumber ((op.toNat : Int) - 0x50) := by
  simp only [Opcode.ofByte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hhi]

/-- The legacy evaluation of a witness-program scriptPubKey `OP_n <program>`
(`n` from 1 to 16, a program of at most 75 bytes) on an empty stack leaves the
program on top of the number `n`. -/
theorem eval_witnessProgramScript (flags : Flags) (checker : SignatureChecker) {op : UInt8}
    {program : List UInt8} (hlo : 0x51 ≤ op.toNat) (hhi : op.toNat ≤ 0x60)
    (hlen : program.length ≤ 75) :
    eval flags .base checker 0 (op :: UInt8.ofNat program.length :: program) [] =
      .ok [program, ScriptNum.encode ((op.toNat : Int) - 0x50)] := by
  have hread := Token.read_of_lt (op := op) (by omega) (UInt8.ofNat program.length :: program)
  have hpush := read_directPush hlen
  have hsize : (UInt8.ofNat program.length).toNat = program.length := by simp; omega
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega), run_cons_of_read _ hread]
  simp only [step, dispatch, countOpcode, SigVersion.isPreTapscript,
    Opcode.ofByte_of_smallNumber hlo hhi, Opcode.isDisabled, ExecState.initial, execute, push]
  simp only [show ¬ 0x60 < op.toNat by omega, decide_false, Bool.and_false, Bool.false_eq_true,
    ite_false, List.length_nil, Nat.not_lt_zero, bind, Except.bind, checkStackSize, Nat.zero_add]
  simp only [List.all_nil, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
    show ¬ 1000 < 1 by omega]
  rw [run_cons_of_read _ hpush, step_push (by simp only; omega) (by simp only; omega) rfl
    (by simp)]
  simp [run_nil, Except.map]

/-- Under WITNESS, a native witness program of version 1 to 16 (opcode
`0x51 … 0x60`) with a program of 2 to 40 bytes that is not an active
Taproot output (not a 32-byte version 1 program, or TAPROOT off) is spent by
the empty scriptSig with every witness — provided the program, the top of
the scriptPubKey's final stack, is true as a stack element. -/
theorem verifyScript_upgradable {flags : Flags} (hwitness : flags.witness = true)
    (ctx : SpendContext) {op : UInt8} {program : List UInt8} (witness : List (List UInt8))
    (hlo : 0x51 ≤ op.toNat) (hhi : op.toNat ≤ 0x60)
    (hmin : 2 ≤ program.length) (hmax : program.length ≤ 40)
    (hTaproot : ¬ (op.toNat = 0x51 ∧ program.length = 32) ∨ flags.taproot = false)
    (htrue : castToBool program = true) :
    verifyScript flags ctx [] (op :: UInt8.ofNat program.length :: program) witness = .ok () := by
  have hop0 : op ≠ 0 := by intro h; subst h; simp at hlo
  have hprogram : witnessProgram? (op :: UInt8.ofNat program.length :: program) =
      some (op.toNat - 0x50, program) := by
    simp only [witnessProgram?, List.length_cons]
    rw [ite_eq_left (by simp only [UInt8.toNat_ofNat']; omega)]
    simp [hop0]
  have hwp : verifyWitnessProgram flags ctx witness (op.toNat - 0x50) program false = .ok () := by
    rcases hTaproot with hnot | hoff
    · exact verifyWitnessProgram_upgradable _ _ _ (by omega) (by simp only [and_true]; omega)
    · by_cases hv : op.toNat - 0x50 = 1 ∧ program.length = 32
      · rw [hv.1]; exact verifyWitnessProgram_taproot_off hoff _ _ hv.2
      · exact verifyWitnessProgram_upgradable _ _ _ (by omega) (by tauto)
  have hp2sh : isPayToScriptHash (op :: UInt8.ofNat program.length :: program) = false := by
    have : op ≠ 0xa9 := by intro h; subst h; simp at hhi
    simp [isPayToScriptHash, this]
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none) []
      (op :: UInt8.ofNat program.length :: program) = .ok [] := by
    simp [verifyLegacyStacks, eval_nil,
      eval_witnessProgramScript (program := program) _ _ hlo hhi (by omega), htrue]
  unfold verifyScript
  simp [hlegacy, bind, Except.bind, hwitness, hprogram, hwp, Except.map, hp2sh]

/-! ## Taproot -/

/-- With TAPROOT on, a Taproot key-path spend (one element left after the
annex is removed) verifies exactly when the signature's hash-type rule
(`schnorrHashType`: 64 bytes with hash type 0, or 65 bytes whose last byte is
a non-zero hash type) gives a hash type and a 64-byte body, the BIP341
signature hash for that hash type with the witness's annex and no extension
is defined, and `Schnorr.verify` of the output key (the program) accepts the
body on it. -/
theorem verifyWitnessProgram_keyPath_eq_ok_iff {flags : Flags} (htaproot : flags.taproot = true)
    (ctx : SpendContext) {witness : List (List UInt8)} {program sig : List UInt8}
    (hlen : program.length = 32) (hstrip : Taproot.stripAnnex witness = [sig]) :
    verifyWitnessProgram flags ctx witness 1 program false = .ok () ↔
      ∃ hashType body sighash, SpendContext.schnorrHashType sig = some (hashType, body) ∧
        Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType (Taproot.annex? witness) none =
          some sighash ∧
        Schnorr.verify program sighash.bytes body = true := by
  have hkey : verifyWitnessProgram flags ctx witness 1 program false =
      ctx.checkSchnorrSignature (Taproot.annex? witness) none sig program := by
    simp [verifyWitnessProgram, hlen, htaproot, verifyTaproot, hstrip]
  rw [hkey, SpendContext.checkSchnorrSignature_eq_ok_iff]

/-- A parsed control block's leaf version is its first byte with the parity
bit cleared. -/
theorem Taproot.ControlBlock.parse_leafVersion {first : UInt8} {rest : List UInt8}
    {cb : Taproot.ControlBlock} (h : Taproot.ControlBlock.parse (first :: rest) = some cb) :
    cb.leafVersion = first &&& 0xfe := by
  unfold Taproot.ControlBlock.parse at h
  split_ifs at h
  cases h
  rfl

/-- With TAPROOT on, a Taproot script-path spend whose leaf has version
`0xc0` (tapscript) and whose leaf script's `OP_SUCCESSx` pre-scan finds a
success opcode verifies, for every witness whose control block and leaf
script pass the commitment check — whatever the other elements and the
annex. -/
theorem verifyWitnessProgram_opSuccess {flags : Flags} (htaproot : flags.taproot = true)
    (ctx : SpendContext) {witness : List (List UInt8)}
    {program controlRest script : List UInt8} {first : UInt8} {inputs : List (List UInt8)}
    (hlen : program.length = 32)
    (hstrip : (Taproot.stripAnnex witness).reverse = (first :: controlRest) :: script :: inputs)
    (hleaf : first &&& 0xfe = tapscriptLeafVersion)
    (hcommit : Taproot.verifyScriptPath program (first :: controlRest) script = true)
    (hscan : OpSuccessScan.scan script = .found) :
    verifyWitnessProgram flags ctx witness 1 program false = .ok () := by
  obtain ⟨-, cb, hcb, -⟩ := (Taproot.verifyScriptPath_eq_true_iff _ _ _).mp hcommit
  have hv : cb.leafVersion = tapscriptLeafVersion :=
    (Taproot.ControlBlock.parse_leafVersion hcb).trans hleaf
  simp [verifyWitnessProgram, hlen, htaproot, verifyTaproot, hstrip, hcb, hcommit, hv,
    executeWitnessScript, hscan]

/-- Under WITNESS and TAPROOT, spending the scriptPubKey `OP_1 <q>` of a
32-byte output key `q` that is true as a stack element, with an empty
scriptSig, is exactly `verifyTaproot` on the witness and `q`. -/
theorem verifyScript_eq_verifyTaproot {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {q : List UInt8} (hlen : q.length = 32)
    (htrue : castToBool q = true) (witness : List (List UInt8)) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q) witness = verifyTaproot flags ctx witness q := by
  have h20 : (0x20 : UInt8) = UInt8.ofNat q.length := by rw [hlen]; rfl
  have hprogram : witnessProgram? (0x51 :: 0x20 :: q) = some (1, q) := by
    simp [witnessProgram?, hlen]
  have hp2sh : isPayToScriptHash (0x51 :: 0x20 :: q) = false := by
    simp [isPayToScriptHash]
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none) []
      (0x51 :: 0x20 :: q) = .ok [] := by
    rw [h20]
    simp [verifyLegacyStacks, eval_nil,
      eval_witnessProgramScript (op := 0x51) (program := q) _ _ (by decide) (by decide)
        (by omega), htrue]
  have hwp :
      verifyWitnessProgram flags ctx witness 1 q false = verifyTaproot flags ctx witness q := by
    simp [verifyWitnessProgram, hlen, htaproot]
  unfold verifyScript
  rw [hlegacy]
  simp only [hwitness, hprogram, hp2sh, hwp]
  cases hv : verifyTaproot flags ctx witness q <;>
    simp [bind, Except.bind, Except.map]

/-- Two spends of the same input of transactions with the same witness-free
body, with the same spent outputs, get the same `VerifyScript` verdict for
every scriptSig, scriptPubKey and witness: witnesses are never signed, and
everything else the rule reads is in the body. -/
theorem verifyScript_eq_of_body_eq {spentOutputs : List TxOut} {index : Nat} {tx₁ tx₂ : Tx}
    (h : tx₁.body = tx₂.body) (flags : Flags) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) :
    verifyScript flags ⟨spentOutputs, index, tx₁⟩ scriptSig scriptPubKey witness =
      verifyScript flags ⟨spentOutputs, index, tx₂⟩ scriptSig scriptPubKey witness := by
  have hc := SpendContext.signatureChecker_eq_of_body_eq (spentOutputs := spentOutputs)
    (index := index) h
  have hs := SpendContext.checkSchnorrSignature_eq_of_body_eq (spentOutputs := spentOutputs)
    (index := index) h
  simp only [verifyScript, verifyPayToScriptHash, verifyWitnessProgram, verifyTaproot, hc, hs]

end BtcLean.Script
