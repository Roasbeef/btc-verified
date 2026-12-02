import BtcLean.Script.Interpreter.SignatureChecker
import BtcLean.Script.Spend.SpendContext
import BtcLean.Script.Spend.SpendError
import BtcLean.Script.Sighash.Legacy
import BtcLean.Script.Sighash.WitnessV0
import BtcLean.Script.Sighash.Taproot
import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Crypto.Secp256k1.Schnorr

/-!
  # The transaction signature checker

  Bitcoin Core's `GenericTransactionSignatureChecker`
  (`src/script/interpreter.cpp:1640-1783`, v28.0) for one input of a
  transaction: the answers the interpreter delegates
  (`SignatureChecker`), computed from the `SpendContext`.

  * ECDSA (`CheckECDSASignature`, `:1648-1670`): an empty signature fails;
    otherwise its last byte is the hash type and the rest is the DER
    signature. The digest is `Sighash.legacy` under `SigVersion.base` and
    `Sighash.witnessV0` (with the spent amount) under
    `SigVersion.witnessV0`; the script code is the one the interpreter
    passes, already cut at the last `OP_CODESEPARATOR` and, for legacy
    scripts, already `FindAndDelete`d. Verification is
    `Ecdsa.verifyEncoded false`: `CheckECDSASignature` itself runs no
    encoding check — `CPubKey::Verify` uses the lax DER parser — because the
    BIP66 rule lives in `EvalScript` (`CheckSignatureEncoding`), which this
    repository's interpreter already applies under DERSIG before asking the
    checker. Passing `true` here would wrongly reject lax-DER signatures in
    pre-BIP66 validation. A public key that is not a valid SEC1 encoding of
    exactly its tag's length fails in `parseSec1`, as Core's
    `CPubKey::IsValid` and `secp256k1_ec_pubkey_parse` reject it.
  * Schnorr (`CheckSchnorrSignature`, `:1673-1698`): a 64-byte signature
    has hash type `0x00` (`SIGHASH_DEFAULT`); a 65-byte one has its last
    byte as hash type, which must not be `0x00`; any other length fails.
    The digest is `Sighash.taproot` with the input's annex and, in tapscript,
    the BIP342 extension (tapleaf hash, key version 0, code-separator
    position); a key-path signature has no extension. Verification is
    `Schnorr.verify` under the 32-byte key.
  * `CheckLockTime` (`:1701-1735`): the operand and the transaction lock
    time must be on the same side of 500,000,000 (heights against heights,
    times against times), the operand must not exceed the lock time, and
    the input's sequence must not be final (`0xFFFFFFFF`).
  * `CheckSequence` (`:1738-1783`): the transaction version must be at least
    2 (compared unsigned: v28.0 stores `version` as `uint32_t`), the input's
    sequence must not have its disable bit (`1 <<< 31`) set, and after
    masking both to the type flag (`1 <<< 22`) and the low 16 bits they must
    be of the same type and the operand must not exceed the sequence.

  `SpendContext.signatureChecker` packages the four answers for one script
  execution, given the per-spend extras tapscript needs: the annex and the
  tapleaf hash. Its Schnorr answer is `checkSchnorrSignature`'s, with the
  failure named by the interpreter's error of the same Core code
  (`SCHNORR_SIG_SIZE`, `SCHNORR_SIG_HASHTYPE` or `SCHNORR_SIG`). Without a
  tapleaf hash (outside tapscript) the Schnorr answer is a `schnorrSig`
  failure; the interpreter never asks for it there.

  Checked claims:
  * `checkEcdsa_nil`: an empty ECDSA signature never verifies.
  * `checkEcdsa_tapscript`: ECDSA is never accepted under the tapscript
    signature version.
  * `checkSchnorrSignature_of_length_ne`: a Schnorr signature that is
    neither 64 nor 65 bytes fails with `schnorrSigSize`.
  * `checkSchnorrSignature_zero_hashType`: a 65-byte Schnorr signature
    ending in `0x00` fails with `schnorrSigHashType`.
  * `checkSchnorrSignature_eq_ok_iff`: a Schnorr signature is accepted
    exactly when its hash-type rule gives a hash type and a 64-byte body, the
    Taproot signature hash for that hash type is defined, and `Schnorr.verify`
    accepts the body on it.
  * `checkSchnorrSignature_error`: every failure of the Schnorr check is
    one of the three Schnorr codes.
  * `signatureChecker_checkSchnorr`: in tapscript the checker's Schnorr
    answer is `checkSchnorrSignature` under the leaf's extension, with the
    failure under the same Core name.
  * `checkLockTime_final`: a final input sequence fails every lock-time
    check.
  * `checkSequence_version_lt`: a transaction version below 2 fails every
    sequence check.
  * `checkSchnorrSignature_eq_of_body_eq`, `signatureChecker_eq_of_body_eq`:
    every answer of the checker depends on the spending transaction only
    through its witness-free body.
-/

namespace BtcLean.Script

open BtcLean.Secp256k1

namespace SpendContext

/-! ## ECDSA -/

/-- The ECDSA signature hash for a script code, signature version and hash
type: `Sighash.legacy` for legacy scripts, `Sighash.witnessV0` with the spent
amount for witness v0 scripts, and none in tapscript, which has no ECDSA. -/
def ecdsaSighash (ctx : SpendContext) (scriptCode : List UInt8) (sigVersion : SigVersion)
    (hashType : UInt32) : Option Hash256 :=
  match sigVersion with
  | .base => some (Sighash.legacy scriptCode ctx.tx ctx.index hashType)
  | .witnessV0 => some (Sighash.witnessV0 scriptCode ctx.amount ctx.tx ctx.index hashType)
  | .tapscript => none

/-- `CheckECDSASignature`: split the hash-type byte off a non-empty
signature and verify the remaining DER bytes (lax parser, low-S
normalisation) under the SEC1 public key on the signature hash. -/
def checkEcdsa (ctx : SpendContext) (sig pubkey scriptCode : List UInt8)
    (sigVersion : SigVersion) : Bool :=
  match sig.getLast? with
  | none => false
  | some hashType =>
    match ctx.ecdsaSighash scriptCode sigVersion hashType.toUInt32 with
    | none => false
    | some sighash => Ecdsa.verifyEncoded false pubkey sig.dropLast sighash.bytes

/-- An empty ECDSA signature never verifies. -/
theorem checkEcdsa_nil (ctx : SpendContext) (pubkey scriptCode : List UInt8)
    (sigVersion : SigVersion) : ctx.checkEcdsa [] pubkey scriptCode sigVersion = false := rfl

/-- No ECDSA signature verifies under the tapscript signature version. -/
theorem checkEcdsa_tapscript (ctx : SpendContext) (sig pubkey scriptCode : List UInt8) :
    ctx.checkEcdsa sig pubkey scriptCode .tapscript = false := by
  unfold checkEcdsa
  split <;> rfl

/-! ## Schnorr -/

/-- The BIP341 hash-type rule for a Schnorr signature: a 64-byte signature
has hash type `0x00` and is its own body; a 65-byte signature whose last
byte is not `0x00` has that byte as hash type and its first 64 bytes as
body; every other signature has none. -/
def schnorrHashType (sig : List UInt8) : Option (UInt8 × List UInt8) :=
  if sig.length = 64 then some (0, sig)
  else if sig.length = 65 ∧ sig.getLast? ≠ some 0 then
    some ((sig.getLast?).getD 0, sig.dropLast)
  else none

/-- Verify a Schnorr signature body under a hash type: the Taproot signature
hash must be defined, and `Schnorr.verify` must accept the body on it. -/
def verifySchnorrWith (ctx : SpendContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (pubkey : List UInt8) (hashType : UInt8)
    (body : List UInt8) : Except SpendError Unit :=
  match Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType annex ext with
  | none => .error .schnorrSigHashType
  | some sighash => if Schnorr.verify pubkey sighash.bytes body then .ok () else .error .schnorrSig

/-- `CheckSchnorrSignature` under a 32-byte public key, with the input's
annex and, in tapscript, the BIP342 extension: fail on a length other than
64 or 65 and on an explicit `0x00` hash type, then verify. -/
def checkSchnorrSignature (ctx : SpendContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (sig pubkey : List UInt8) :
    Except SpendError Unit :=
  if sig.length = 64 then ctx.verifySchnorrWith annex ext pubkey 0 sig
  else if sig.length = 65 then
    if sig.getLast? = some 0 then .error .schnorrSigHashType
    else ctx.verifySchnorrWith annex ext pubkey ((sig.getLast?).getD 0) sig.dropLast
  else .error .schnorrSigSize

/-- A Schnorr signature of a length other than 64 or 65 bytes fails with
`schnorrSigSize`. -/
theorem checkSchnorrSignature_of_length_ne (ctx : SpendContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) {sig : List UInt8} (pubkey : List UInt8)
    (h64 : sig.length ≠ 64) (h65 : sig.length ≠ 65) :
    ctx.checkSchnorrSignature annex ext sig pubkey = .error .schnorrSigSize := by
  simp [checkSchnorrSignature, h64, h65]

/-- A 65-byte Schnorr signature whose last byte is `0x00` fails with
`schnorrSigHashType`. -/
theorem checkSchnorrSignature_zero_hashType (ctx : SpendContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) {sig : List UInt8} (pubkey : List UInt8)
    (h65 : sig.length = 65) (hlast : sig.getLast? = some 0) :
    ctx.checkSchnorrSignature annex ext sig pubkey = .error .schnorrSigHashType := by
  simp [checkSchnorrSignature, h65, hlast]

/-- A Schnorr signature is accepted exactly when the hash-type rule gives a
hash type and a body, the Taproot signature hash (with the given annex and
extension) is defined for that hash type, and `Schnorr.verify` accepts the
body under the key on that hash. -/
theorem checkSchnorrSignature_eq_ok_iff (ctx : SpendContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (sig pubkey : List UInt8) :
    ctx.checkSchnorrSignature annex ext sig pubkey = .ok () ↔
      ∃ hashType body sighash, schnorrHashType sig = some (hashType, body) ∧
        Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType annex ext = some sighash ∧
        Schnorr.verify pubkey sighash.bytes body = true := by
  have verify_iff (hashType : UInt8) (body : List UInt8) :
      ctx.verifySchnorrWith annex ext pubkey hashType body = .ok () ↔
        ∃ sighash, Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType annex ext =
          some sighash ∧ Schnorr.verify pubkey sighash.bytes body = true := by
    unfold verifySchnorrWith
    split
    · rename_i h; simp [h]
    · rename_i sighash h
      simp only [h, Option.some.injEq, exists_eq_left']
      split <;> simp_all
  unfold checkSchnorrSignature schnorrHashType
  by_cases h64 : sig.length = 64
  · simp only [h64, ite_true, Option.some.injEq, Prod.mk.injEq, verify_iff]
    constructor
    · rintro ⟨sighash, h₁, h₂⟩; exact ⟨0, sig, sighash, ⟨rfl, rfl⟩, h₁, h₂⟩
    · rintro ⟨_, _, sighash, ⟨rfl, rfl⟩, h₁, h₂⟩; exact ⟨sighash, h₁, h₂⟩
  · simp only [h64, ite_false]
    by_cases h65 : sig.length = 65
    · by_cases hz : sig.getLast? = some 0
      · simp [h65, hz]
      · simp only [h65, hz, ite_false, ne_eq, not_false_eq_true, and_self, ite_true,
          Option.some.injEq, Prod.mk.injEq, verify_iff]
        constructor
        · rintro ⟨sighash, h₁, h₂⟩; exact ⟨_, _, sighash, ⟨rfl, rfl⟩, h₁, h₂⟩
        · rintro ⟨_, _, sighash, ⟨rfl, rfl⟩, h₁, h₂⟩; exact ⟨sighash, h₁, h₂⟩
    · simp [h65]

/-! ## Lock times -/

/-- The lock-time threshold: values below it are block heights, values at or
above it are UNIX times (`LOCKTIME_THRESHOLD`). -/
def lockTimeThreshold : Int := 500000000

/-- `CheckLockTime`: the operand and the transaction lock time are of the
same kind, the operand does not exceed the lock time, and the input is not
final. -/
def checkLockTime (ctx : SpendContext) (lockTime : Int) : Bool :=
  let txLockTime : Int := ctx.tx.body.lockTime.toNat
  let sameKind :=
    (decide (txLockTime < lockTimeThreshold) && decide (lockTime < lockTimeThreshold)) ||
      (decide (lockTimeThreshold ≤ txLockTime) && decide (lockTimeThreshold ≤ lockTime))
  match ctx.input with
  | none => false
  | some input => sameKind && decide (lockTime ≤ txLockTime) && input.sequence != 0xffffffff

/-- An input with the final sequence `0xFFFFFFFF` fails every lock-time
check. -/
theorem checkLockTime_final {ctx : SpendContext} {input : TxIn} (hinput : ctx.input = some input)
    (hfinal : input.sequence = 0xffffffff) (lockTime : Int) :
    ctx.checkLockTime lockTime = false := by
  simp [checkLockTime, hinput, hfinal]

/-- The sequence-number bits with consensus meaning for relative lock times:
the type flag `1 <<< 22` and the low 16 bits. -/
def sequenceLockTimeMask : Nat := 0x40ffff

/-- The relative lock-time type flag: set for time-based, clear for
height-based (`SEQUENCE_LOCKTIME_TYPE_FLAG`). -/
def sequenceLockTimeTypeFlag : Nat := 0x400000

/-- `CheckSequence`, for the non-negative operands the interpreter asks
about: version at least 2, the input's disable bit clear, and after masking,
operand and sequence of the same type with the operand not larger. -/
def checkSequence (ctx : SpendContext) (sequence : Int) : Bool :=
  match ctx.input with
  | none => false
  | some input =>
    let txSequence := input.sequence.toNat
    let txMasked := txSequence &&& sequenceLockTimeMask
    let masked := sequence.toNat &&& sequenceLockTimeMask
    decide (2 ≤ ctx.tx.body.version) && !txSequence.testBit 31 &&
      ((decide (txMasked < sequenceLockTimeTypeFlag) &&
          decide (masked < sequenceLockTimeTypeFlag)) ||
        (decide (sequenceLockTimeTypeFlag ≤ txMasked) &&
          decide (sequenceLockTimeTypeFlag ≤ masked))) &&
      decide (masked ≤ txMasked)

/-- A transaction whose version is below 2 fails every sequence check. -/
theorem checkSequence_version_lt {ctx : SpendContext} (hversion : ctx.tx.body.version < 2)
    (sequence : Int) : ctx.checkSequence sequence = false := by
  unfold checkSequence
  split
  · rfl
  · have hnot : ¬ (2 ≤ ctx.tx.body.version) := by
      rw [UInt32.le_iff_toNat_le]
      rw [UInt32.lt_iff_toNat_lt] at hversion
      simp only [UInt32.reduceToNat] at hversion ⊢
      omega
    simp [hnot]

/-! ## The checker -/

/-- The interpreter's name for a failure of `checkSchnorrSignature`: the
three Schnorr codes keep their Core name. `checkSchnorrSignature` returns no
other error; the remaining spend errors map to `schnorrSig`. -/
def schnorrScriptError : SpendError → ScriptError
  | .schnorrSigSize => .schnorrSigSize
  | .schnorrSigHashType => .schnorrSigHashType
  | _ => .schnorrSig

/-- Every error `checkSchnorrSignature` returns is one of the three Schnorr
codes. -/
theorem checkSchnorrSignature_error (ctx : SpendContext) (annex : Option (List UInt8))
    (ext : Option Sighash.ScriptPathExtension) (sig pubkey : List UInt8) {e : SpendError}
    (h : ctx.checkSchnorrSignature annex ext sig pubkey = .error e) :
    e = .schnorrSigSize ∨ e = .schnorrSigHashType ∨ e = .schnorrSig := by
  unfold checkSchnorrSignature verifySchnorrWith at h
  split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h <;> simp

/-- The signature checker for one script execution of this spend, given the
input's annex and, in tapscript, the executing leaf's tapleaf hash. -/
def signatureChecker (ctx : SpendContext) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) : SignatureChecker where
  checkEcdsa := ctx.checkEcdsa
  checkSchnorr sig pubkey codeSeparatorPosition :=
    match tapleafHash with
    | none => .error .schnorrSig
    | some leaf =>
      (ctx.checkSchnorrSignature annex
          (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition })
          sig pubkey).mapError schnorrScriptError
  checkLockTime := ctx.checkLockTime
  checkSequence := ctx.checkSequence

/-- In tapscript, the checker's Schnorr answer is `checkSchnorrSignature` with
the leaf's BIP342 extension, its error renamed to the interpreter's Schnorr
code of the same Core name. -/
theorem signatureChecker_checkSchnorr (ctx : SpendContext) (annex : Option (List UInt8))
    (leaf : Hash256) (sig pubkey : List UInt8) (codeSeparatorPosition : UInt32) :
    (ctx.signatureChecker annex (some leaf)).checkSchnorr sig pubkey codeSeparatorPosition =
      (ctx.checkSchnorrSignature annex
          (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition })
          sig pubkey).mapError schnorrScriptError := rfl

/-- Two spends of the same input of transactions with the same witness-free
body, with the same spent outputs, accept the same Schnorr signatures:
witnesses are never signed. -/
theorem checkSchnorrSignature_eq_of_body_eq {spentOutputs : List TxOut} {index : Nat}
    {tx₁ tx₂ : Tx} (h : tx₁.body = tx₂.body) :
    (⟨spentOutputs, index, tx₁⟩ : SpendContext).checkSchnorrSignature =
      (⟨spentOutputs, index, tx₂⟩ : SpendContext).checkSchnorrSignature := by
  funext annex ext sig pubkey
  simp only [checkSchnorrSignature, verifySchnorrWith, Sighash.Taproot.taproot_eq_of_body_eq h]

/-- Two spends of the same input of transactions with the same witness-free
body, with the same spent outputs, have the same signature checker. -/
theorem signatureChecker_eq_of_body_eq {spentOutputs : List TxOut} {index : Nat}
    {tx₁ tx₂ : Tx} (h : tx₁.body = tx₂.body) :
    (⟨spentOutputs, index, tx₁⟩ : SpendContext).signatureChecker =
      (⟨spentOutputs, index, tx₂⟩ : SpendContext).signatureChecker := by
  funext annex leaf
  have hs := checkSchnorrSignature_eq_of_body_eq (spentOutputs := spentOutputs) (index := index) h
  have he : (⟨spentOutputs, index, tx₁⟩ : SpendContext).checkEcdsa =
      (⟨spentOutputs, index, tx₂⟩ : SpendContext).checkEcdsa := by
    funext sig pubkey scriptCode sigVersion
    simp only [checkEcdsa, ecdsaSighash, Sighash.legacy, Sighash.witnessV0, amount, h]
  have hl : (⟨spentOutputs, index, tx₁⟩ : SpendContext).checkLockTime =
      (⟨spentOutputs, index, tx₂⟩ : SpendContext).checkLockTime := by
    funext n; simp only [checkLockTime, input, h]
  have hq : (⟨spentOutputs, index, tx₁⟩ : SpendContext).checkSequence =
      (⟨spentOutputs, index, tx₂⟩ : SpendContext).checkSequence := by
    funext n; simp only [checkSequence, input, h]
  simp only [signatureChecker, he, hl, hq, hs]

end SpendContext

end BtcLean.Script
