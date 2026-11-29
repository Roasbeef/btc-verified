import BtcVerified.Script.Sighash.Common
import BtcVerified.Script.Token
import BtcVerified.Transaction.Tx
/-!
  # The legacy signature hash

  The original `SignatureHash` algorithm, used by every signature check
  outside SegWit (bare, P2SH and their nested scripts). The digest is the
  double SHA-256 of a modified copy of the spending transaction in its legacy
  serialization, followed by the 4-byte little-endian hash type, as Bitcoin
  Core's `CTransactionSignatureSerializer` writes it
  (`src/script/interpreter.cpp`):

  * the version and lock time unchanged;
  * every input's outpoint; the signed input's `scriptSig` replaced by the
    script code with its `OP_CODESEPARATOR` opcodes dropped, every other
    input's by the empty script;
  * with `SIGHASH_NONE` or `SIGHASH_SINGLE`, every other input's sequence
    zeroed; with `SIGHASH_ANYONECANPAY`, only the signed input present;
  * with `SIGHASH_NONE`, no outputs; with `SIGHASH_SINGLE`, the outputs up to
    and including the signed input's index, all but the last blanked to value
    `-1` and an empty script; otherwise every output.

  The `SIGHASH_SINGLE` bug: when the signed index has no matching output, Core
  returns `uint256::ONE` (`Sighash.one`, the bytes `01 00 … 00`) instead of a
  digest, and the signature check proceeds against that constant.

  An `index` past the last input has no consensus meaning — script
  verification only signs its own input, and current Core asserts it never
  happens. The function stays total by returning `Sighash.one` there as well,
  the value Core's `SignatureHash` historically returned for that case.

  ## Script-code processing

  `findAndDelete` is consensus `FindAndDelete`, which legacy `OP_CHECKSIG`
  and `OP_CHECKMULTISIG` apply to the script code before hashing (removing the
  signature's own push). It walks the script token by token with `Token.read`;
  at each token boundary it removes every back-to-back occurrence of the
  pattern, then advances one token. A pattern occurrence that starts inside a
  push payload is kept. When a token fails to read, the unparsed tail is kept
  unchanged. An empty pattern removes nothing.

  Separator removal is `SerializeScriptCode`. It is written down exactly,
  including its behaviour on a script that stops tokenizing: Core's length
  prefix is the script length minus the separators found, while the bytes
  written stop at the reader's position inside the failed token (after the
  opcode and any complete length field). Such a script fails execution when
  the interpreter reaches the bad token, so this case never decides a valid
  spend; it is reproduced only so the function agrees with Core everywhere.

  Checked claims:

  * `findAndDelete_nil`: deleting the empty pattern returns the script.
  * `findAndDelete_of_not_infix`: deleting a pattern that does not occur in
    the script returns the script.
  * `findAndDelete_self`: deleting a nonempty script from itself leaves
    nothing.
  * `findAndDelete_length_le`: deletion never lengthens a script.
  * `legacy_of_length_le_index`: an index without an input yields
    `Sighash.one`.
  * `legacy_single_bug`: `SIGHASH_SINGLE` at an index without a matching
    output yields `Sighash.one`.
  * `legacy_eq_digest`: in every other case the result is the double SHA-256
    of `legacyPreimage`.
  * `legacy_eq_of_inputCommitments`: the digest sees inputs only through
    their outpoints and sequences — never a `scriptSig` or a witness.
  * `legacy_anyoneCanPay_eq`: under `SIGHASH_ANYONECANPAY` the digest sees
    only the signed input.
  * `legacy_none_eq`: under `SIGHASH_NONE` the digest sees no output.
  * `legacy_single_eq`: under `SIGHASH_SINGLE` the digest sees only the
    output at the signed index.
-/

namespace BtcVerified.Script.Sighash

open BtcVerified.Serialize

/-! ## `FindAndDelete` -/

/-- The token-aligned scan behind `findAndDelete`: at the current boundary,
strip the pattern while it is a prefix, otherwise copy one token and continue
after it; a token that fails to read ends the scan with the remaining bytes
kept. -/
def findAndDeleteFrom (pattern : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | op :: rest =>
    if pattern ≠ [] ∧ pattern <+: op :: rest then
      findAndDeleteFrom pattern ((op :: rest).drop pattern.length)
    else
      match _hr : Token.read op rest with
      | none => op :: rest
      | some (t, rest') => (op :: rest).take t.byteSize ++ findAndDeleteFrom pattern rest'
termination_by script => script.length
decreasing_by
  · rename_i h
    obtain ⟨hne, hpre⟩ := h
    have hlen := hpre.length_le
    have hpos : 0 < pattern.length := List.length_pos_iff.mpr hne
    simp only [List.length_drop, List.length_cons] at hlen ⊢
    omega
  · exact Token.read_progress _hr

/-- Consensus `FindAndDelete`: remove from `script` every occurrence of
`pattern` that begins at a token boundary, where a boundary reached by
removing an occurrence counts as one. An empty pattern removes nothing. -/
def findAndDelete (script pattern : List UInt8) : List UInt8 :=
  findAndDeleteFrom pattern script

/-- A scan that never meets a removable occurrence reproduces its input: if
the pattern is empty or not an infix of the script, the scan returns the
script. -/
theorem findAndDeleteFrom_of_not_infix (pattern script : List UInt8)
    (h : pattern = [] ∨ ¬ pattern <:+: script) : findAndDeleteFrom pattern script = script := by
  fun_induction findAndDeleteFrom pattern script with
  | case1 => rfl
  | case2 op rest hmatch _ =>
    exfalso
    rcases h with h | h
    · exact hmatch.1 h
    · exact h hmatch.2.isInfix
  | case3 op rest _ _ => rfl
  | case4 op rest _ t rest' hr ih =>
    have hrest : rest' = (op :: rest).drop t.byteSize := (Token.read_consumes hr).2.2.1
    have hsuffix : rest' <:+ op :: rest := hrest ▸ List.drop_suffix _ _
    rw [ih (h.imp_right fun hn hi => hn (hi.trans hsuffix.isInfix)), hrest,
      List.take_append_drop]

/-- Deleting the empty pattern returns the script unchanged. -/
theorem findAndDelete_nil (script : List UInt8) : findAndDelete script [] = script :=
  findAndDeleteFrom_of_not_infix _ _ (Or.inl rfl)

/-- Deleting a pattern that is not an infix of the script returns the script
unchanged. -/
theorem findAndDelete_of_not_infix {script pattern : List UInt8}
    (h : ¬ pattern <:+: script) : findAndDelete script pattern = script :=
  findAndDeleteFrom_of_not_infix _ _ (Or.inr h)

/-- Deleting a nonempty script from itself leaves the empty script. -/
theorem findAndDelete_self {script : List UInt8} (h : script ≠ []) :
    findAndDelete script script = [] := by
  cases script with
  | nil => exact absurd rfl h
  | cons op rest =>
    unfold findAndDelete
    rw [findAndDeleteFrom, ite_eq_left ⟨h, List.prefix_refl _⟩, List.drop_length,
      findAndDeleteFrom]

/-- The token-aligned scan never returns more bytes than it was given. -/
theorem findAndDeleteFrom_length_le (pattern script : List UInt8) :
    (findAndDeleteFrom pattern script).length ≤ script.length := by
  fun_induction findAndDeleteFrom pattern script with
  | case1 => exact le_refl _
  | case2 op rest _ ih => exact ih.trans (by simp)
  | case3 op rest _ _ => exact le_refl _
  | case4 op rest _ t rest' hr ih =>
    have hcount := (Token.read_consumes hr).2.2.2
    rw [List.length_append]
    have htake := List.length_take_le t.byteSize (op :: rest)
    omega

/-- `findAndDelete` never lengthens a script. -/
theorem findAndDelete_length_le (script pattern : List UInt8) :
    (findAndDelete script pattern).length ≤ script.length :=
  findAndDeleteFrom_length_le _ _

/-! ## Script-code serialization -/

/-- The `OP_CODESEPARATOR` opcode byte. -/
def opCodeSeparator : UInt8 := 0xab

/-- The number of `OP_CODESEPARATOR` opcodes among the tokens read before the
script ends or a token fails to read. -/
def countCodeSeparators : List UInt8 → Nat
  | [] => 0
  | op :: rest =>
    match hr : Token.read op rest with
    | none => 0
    | some (_, rest') =>
      (if op = opCodeSeparator then 1 else 0) + countCodeSeparators rest'
termination_by script => script.length
decreasing_by exact Token.read_progress hr

/-- The script-code bytes Core's `SerializeScriptCode` writes: every token
except `OP_CODESEPARATOR`, copied verbatim; at a token that fails to read,
only its opcode and, when complete, its length field. -/
def removeCodeSeparators : List UInt8 → List UInt8
  | [] => []
  | op :: rest =>
    match _hr : Token.read op rest with
    | none =>
      op :: (if Token.lengthFieldSize op ≤ rest.length then
        rest.take (Token.lengthFieldSize op) else [])
    | some (t, rest') =>
      (if op = opCodeSeparator then [] else (op :: rest).take t.byteSize) ++
        removeCodeSeparators rest'
termination_by script => script.length
decreasing_by exact Token.read_progress _hr

/-- The legacy serialization of a script code: a CompactSize count of the
script's length less its separators, then the separator-free bytes. -/
def serializeLegacyScriptCode (scriptCode : List UInt8) : List UInt8 :=
  CompactSize.encode (UInt64.ofNat (scriptCode.length - countCodeSeparators scriptCode)) ++
    removeCodeSeparators scriptCode

/-! ## The legacy preimage -/

/-- The placeholder Core writes for an output `SIGHASH_SINGLE` does not sign:
value `-1` (all 64 bits set) and an empty script. -/
def blankOutput : TxOut := ⟨0xffffffffffffffff, emptyScript⟩

/-- One input of the legacy preimage. The signed input carries the processed
script code and its own sequence; any other input carries the empty script
and, when `zeroSequence` holds, sequence zero. -/
def serializeLegacyInput (scriptCode : List UInt8) (zeroSequence signed : Bool)
    (input : OutPoint × UInt32) : List UInt8 :=
  Codec.encode input.1 ++
    (if signed then serializeLegacyScriptCode scriptCode else Codec.encode emptyScript) ++
    Codec.encode (if !signed && zeroSequence then (0 : UInt32) else input.2)

/-- The input vector of the legacy preimage: only the signed input under
`SIGHASH_ANYONECANPAY`, otherwise every input in order. -/
def legacyInputs (scriptCode : List UInt8) (inputs : List (OutPoint × UInt32)) (index : Nat)
    (hashType : UInt32) : List UInt8 :=
  let zeroSequence := isNone hashType || isSingle hashType
  if anyoneCanPay hashType then
    match inputs[index]? with
    | some input => CompactSize.encode 1 ++ serializeLegacyInput scriptCode zeroSequence true input
    | none => []
  else
    CompactSize.encode (UInt64.ofNat inputs.length) ++
      (inputs.zipIdx.map fun entry =>
        serializeLegacyInput scriptCode zeroSequence (entry.2 == index) entry.1).flatten

/-- The output vector of the legacy preimage: empty under `SIGHASH_NONE`;
under `SIGHASH_SINGLE` the outputs through `index`, all but the last
blanked; otherwise the transaction's outputs as encoded on the wire. -/
def legacyOutputs (outputs : CountedList TxOut) (index : Nat) (hashType : UInt32) :
    List UInt8 :=
  if isNone hashType then
    CompactSize.encode 0
  else if isSingle hashType then
    match outputs.val[index]? with
    | some output =>
      CompactSize.encode (UInt64.ofNat (index + 1)) ++
        (List.replicate index (Codec.encode blankOutput)).flatten ++ Codec.encode output
    | none => []
  else
    Codec.encode outputs

/-- The legacy signature-hash preimage: version, the modified inputs and
outputs, lock time, then the 4-byte little-endian hash type. -/
def legacyPreimage (scriptCode : List UInt8) (body : TxBody) (index : Nat)
    (hashType : UInt32) : List UInt8 :=
  Codec.encode body.version ++ legacyInputs scriptCode (inputCommitments body) index hashType ++
    legacyOutputs body.outputs index hashType ++ Codec.encode body.lockTime ++
    Codec.encode hashType

/-- Whether the legacy algorithm hashes a preimage: the index names an input,
and under `SIGHASH_SINGLE` also an output. -/
def legacyHashes (body : TxBody) (index : Nat) (hashType : UInt32) : Bool :=
  decide (index < body.inputs.val.length) &&
    !(isSingle hashType && decide (body.outputs.val.length ≤ index))

/-- The legacy signature hash of a transaction body for the input at `index`
with the given (already `FindAndDelete`-processed) script code. -/
def legacyBody (scriptCode : List UInt8) (body : TxBody) (index : Nat) (hashType : UInt32) :
    Hash256 :=
  if legacyHashes body index hashType then digest (legacyPreimage scriptCode body index hashType)
  else one

/-- The legacy signature hash (`SignatureHash` for `SigVersion::BASE`) of a
transaction for the input at `index`. Only the witness-free body is read. -/
def legacy (scriptCode : List UInt8) (tx : Tx) (index : Nat) (hashType : UInt32) : Hash256 :=
  legacyBody scriptCode tx.body index hashType

/-! ## Case equations -/

/-- If the index names no input, the legacy signature hash is `Sighash.one`. -/
theorem legacy_of_length_le_index (scriptCode : List UInt8) (tx : Tx) {index : Nat}
    (hashType : UInt32) (h : tx.body.inputs.val.length ≤ index) :
    legacy scriptCode tx index hashType = one := by
  have : ¬ index < tx.body.inputs.val.length := by omega
  simp [legacy, legacyBody, legacyHashes, this]

/-- The `SIGHASH_SINGLE` bug: with base type `SIGHASH_SINGLE` and no output at
the signed index, the legacy signature hash is `Sighash.one`. -/
theorem legacy_single_bug (scriptCode : List UInt8) (tx : Tx) {index : Nat} {hashType : UInt32}
    (hsingle : isSingle hashType = true) (h : tx.body.outputs.val.length ≤ index) :
    legacy scriptCode tx index hashType = one := by
  simp [legacy, legacyBody, legacyHashes, hsingle, h]

/-- When the index names an input and, under `SIGHASH_SINGLE`, an output, the
legacy signature hash is the double SHA-256 of the legacy preimage. -/
theorem legacy_eq_digest (scriptCode : List UInt8) (tx : Tx) {index : Nat} {hashType : UInt32}
    (hin : index < tx.body.inputs.val.length)
    (hout : isSingle hashType = true → index < tx.body.outputs.val.length) :
    legacy scriptCode tx index hashType =
      digest (legacyPreimage scriptCode tx.body index hashType) := by
  have hh : legacyHashes tx.body index hashType = true := by
    by_cases hs : isSingle hashType = true
    · have := hout hs
      have : ¬ tx.body.outputs.val.length ≤ index := by omega
      simp [legacyHashes, hin, hs, this]
    · simp [legacyHashes, hin, hs]
  simp [legacy, legacyBody, hh]

/-! ## What the legacy digest commits to -/

/-- Two transactions whose bodies agree except possibly in `scriptSig`s — and
whatever witnesses they carry — have the same legacy signature hash: equal
version, lock time, outputs, and input outpoints and sequences suffice. -/
theorem legacy_eq_of_inputCommitments (scriptCode : List UInt8) {tx₁ tx₂ : Tx} (index : Nat)
    (hashType : UInt32) (hversion : tx₁.body.version = tx₂.body.version)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (houtputs : tx₁.body.outputs = tx₂.body.outputs)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    legacy scriptCode tx₁ index hashType = legacy scriptCode tx₂ index hashType := by
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  simp only [legacy, legacyBody, legacyHashes, legacyPreimage, hversion, hinputs, houtputs,
    hlockTime, hlen]
  rfl

/-- Under `SIGHASH_ANYONECANPAY`, two transactions agreeing on version, lock
time and outputs, and whose inputs at the signed index exist with equal
outpoints and sequences, have the same legacy signature hash — whatever their
other inputs are, and however many there are. -/
theorem legacy_anyoneCanPay_eq (scriptCode : List UInt8) {tx₁ tx₂ : Tx} {index : Nat}
    {hashType : UInt32} {input₁ input₂ : TxIn} (hacp : anyoneCanPay hashType = true)
    (h₁ : tx₁.body.inputs.val[index]? = some input₁)
    (h₂ : tx₂.body.inputs.val[index]? = some input₂)
    (hprevout : input₁.prevout = input₂.prevout) (hsequence : input₁.sequence = input₂.sequence)
    (hversion : tx₁.body.version = tx₂.body.version)
    (houtputs : tx₁.body.outputs = tx₂.body.outputs)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    legacy scriptCode tx₁ index hashType = legacy scriptCode tx₂ index hashType := by
  have hlt₁ : index < tx₁.body.inputs.val.length := (List.getElem?_eq_some_iff.mp h₁).1
  have hlt₂ : index < tx₂.body.inputs.val.length := (List.getElem?_eq_some_iff.mp h₂).1
  have hin : legacyInputs scriptCode (inputCommitments tx₁.body) index hashType =
      legacyInputs scriptCode (inputCommitments tx₂.body) index hashType := by
    simp [legacyInputs, hacp, inputCommitments_getElem?, h₁, h₂, hprevout, hsequence]
  simp only [legacy, legacyBody, legacyHashes, legacyPreimage, hin, hversion, houtputs,
    hlockTime, hlt₁, hlt₂]

/-- Under `SIGHASH_NONE`, two transactions agreeing on version, lock time and
input outpoints and sequences have the same legacy signature hash, whatever
their outputs. -/
theorem legacy_none_eq (scriptCode : List UInt8) {tx₁ tx₂ : Tx} (index : Nat)
    {hashType : UInt32} (hnone : isNone hashType = true)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    legacy scriptCode tx₁ index hashType = legacy scriptCode tx₂ index hashType := by
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  have hsingle : isSingle hashType = false := by
    simp only [isNone, isSingle, beq_iff_eq] at hnone ⊢
    simp [hnone]
  simp [legacy, legacyBody, legacyHashes, legacyPreimage, legacyOutputs, hnone, hsingle,
    hversion, hinputs, hlockTime, hlen]

/-- Under `SIGHASH_SINGLE`, two transactions agreeing on version, lock time,
input outpoints and sequences, and on the output at the signed index have the
same legacy signature hash, whatever their other outputs. -/
theorem legacy_single_eq (scriptCode : List UInt8) {tx₁ tx₂ : Tx} {index : Nat}
    {hashType : UInt32} {output : TxOut} (hsingle : isSingle hashType = true)
    (h₁ : tx₁.body.outputs.val[index]? = some output)
    (h₂ : tx₂.body.outputs.val[index]? = some output)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    legacy scriptCode tx₁ index hashType = legacy scriptCode tx₂ index hashType := by
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  have hnone : isNone hashType = false := by
    simp only [isNone, isSingle, beq_iff_eq] at hsingle ⊢
    simp [hsingle]
  have hlt₁ : ¬ tx₁.body.outputs.val.length ≤ index := by
    have := (List.getElem?_eq_some_iff.mp h₁).1; omega
  have hlt₂ : ¬ tx₂.body.outputs.val.length ≤ index := by
    have := (List.getElem?_eq_some_iff.mp h₂).1; omega
  simp [legacy, legacyBody, legacyHashes, legacyPreimage, legacyOutputs, hnone, hsingle,
    h₁, h₂, hversion, hinputs, hlockTime, hlen, hlt₁, hlt₂]

end BtcVerified.Script.Sighash
