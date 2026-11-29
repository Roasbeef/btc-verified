import BtcVerified.Script.Sighash.Common
import BtcVerified.Transaction.Tx
/-!
  # The BIP143 (SegWit v0) signature hash

  BIP143 replaced the legacy digest for version-0 witness programs with a
  fixed-shape preimage, so that hashing cost is linear in the transaction and
  every signature commits to the amount it spends:

  1. version (4 bytes LE);
  2. `hashPrevouts`: double SHA-256 of every input's outpoint, or 32 zero
     bytes under `SIGHASH_ANYONECANPAY`;
  3. `hashSequence`: double SHA-256 of every input's sequence, or zero under
     `ANYONECANPAY`, `SINGLE` or `NONE`;
  4. the signed input's outpoint;
  5. the script code, CompactSize-prefixed and taken verbatim (no
     `FindAndDelete`, no separator removal — the caller has already cut it
     after the last executed `OP_CODESEPARATOR`);
  6. the amount the signed input spends (8 bytes LE);
  7. the signed input's sequence;
  8. `hashOutputs`: double SHA-256 of every output under `ALL`; of the one
     output at the signed index under `SINGLE` when it exists; zero otherwise
     (`NONE`, or `SINGLE` without a matching output — there is no `ONE`
     substitute in BIP143);
  9. lock time (4 bytes LE);
  10. the hash type (4 bytes LE).

  The digest is the double SHA-256 of that preimage. It reads the transaction
  only through `Tx.body`, and inputs only through their outpoints and
  sequences, so no `scriptSig` and no witness reaches it.

  An `index` past the last input has no consensus meaning (Core asserts it
  never happens); the function stays total by returning `Sighash.one` there,
  a documented default with no BIP behind it.

  Checked claims:

  * `witnessV0_eq_digest`: for an index naming an input, the result is the
    double SHA-256 of `witnessV0Preimage`.
  * `witnessV0Preimage_eq`: the preimage is the BIP143 field sequence above.
  * `witnessV0_of_length_le_index`: an index without an input yields
    `Sighash.one`.
  * `witnessV0_eq_of_inputCommitments`: the digest sees inputs only through
    their outpoints and sequences — never a `scriptSig` or a witness.
  * `witnessV0_anyoneCanPay_eq`: under `SIGHASH_ANYONECANPAY` the digest sees
    only the signed input.
  * `witnessV0_none_eq`: under `SIGHASH_NONE` the digest sees no output.
  * `witnessV0_single_eq`: under `SIGHASH_SINGLE` the digest sees only the
    output at the signed index, and no output at all when there is none.
-/

namespace BtcVerified.Script.Sighash

open BtcVerified.Serialize

/-- The 32 zero bytes BIP143 commits to in place of an omitted hash. -/
def zeroHash : List UInt8 := List.replicate 32 0

/-- BIP143 `hashPrevouts`: the double SHA-256 of all input outpoints, or zero
under `SIGHASH_ANYONECANPAY`. -/
def hashPrevouts (inputs : List (OutPoint × UInt32)) (hashType : UInt32) : List UInt8 :=
  if anyoneCanPay hashType then zeroHash
  else Sha256.sha256d (encodeElems (inputs.map Prod.fst))

/-- BIP143 `hashSequence`: the double SHA-256 of all input sequences, or zero
under `SIGHASH_ANYONECANPAY`, `SIGHASH_SINGLE` or `SIGHASH_NONE`. -/
def hashSequence (inputs : List (OutPoint × UInt32)) (hashType : UInt32) : List UInt8 :=
  if anyoneCanPay hashType || isSingle hashType || isNone hashType then zeroHash
  else Sha256.sha256d (encodeElems (inputs.map Prod.snd))

/-- BIP143 `hashOutputs`: the double SHA-256 of all outputs; under
`SIGHASH_SINGLE` of the output at `index` alone, or zero when there is none;
zero under `SIGHASH_NONE`. -/
def hashOutputs (outputs : List TxOut) (index : Nat) (hashType : UInt32) : List UInt8 :=
  if isSingle hashType then
    match outputs[index]? with
    | some output => Sha256.sha256d (Codec.encode output)
    | none => zeroHash
  else if isNone hashType then zeroHash
  else Sha256.sha256d (encodeElems outputs)

/-- The BIP143 preimage for the input at `index` spending `amount` with the
given script code; empty when no input is at `index`. -/
def witnessV0Preimage (scriptCode : List UInt8) (amount : UInt64) (body : TxBody)
    (index : Nat) (hashType : UInt32) : List UInt8 :=
  let inputs := inputCommitments body
  match inputs[index]? with
  | none => []
  | some (prevout, sequence) =>
    Codec.encode body.version ++ hashPrevouts inputs hashType ++ hashSequence inputs hashType ++
      Codec.encode prevout ++ serializeScriptCode scriptCode ++ Codec.encode amount ++
      Codec.encode sequence ++ hashOutputs body.outputs.val index hashType ++
      Codec.encode body.lockTime ++ Codec.encode hashType

/-- The BIP143 signature hash of a transaction body for the input at `index`
spending `amount`. -/
def witnessV0Body (scriptCode : List UInt8) (amount : UInt64) (body : TxBody) (index : Nat)
    (hashType : UInt32) : Hash256 :=
  if index < body.inputs.val.length then
    digest (witnessV0Preimage scriptCode amount body index hashType)
  else one

/-- The BIP143 signature hash (`SignatureHash` for `SigVersion::WITNESS_V0`)
of a transaction for the input at `index` spending `amount`. Only the
witness-free body is read. -/
def witnessV0 (scriptCode : List UInt8) (amount : UInt64) (tx : Tx) (index : Nat)
    (hashType : UInt32) : Hash256 :=
  witnessV0Body scriptCode amount tx.body index hashType

/-! ## Case equations -/

/-- If the index names no input, the BIP143 signature hash is `Sighash.one`. -/
theorem witnessV0_of_length_le_index (scriptCode : List UInt8) (amount : UInt64) (tx : Tx)
    {index : Nat} (hashType : UInt32) (h : tx.body.inputs.val.length ≤ index) :
    witnessV0 scriptCode amount tx index hashType = one := by
  have : ¬ index < tx.body.inputs.val.length := by omega
  simp [witnessV0, witnessV0Body, this]

/-- If the index names an input, the BIP143 signature hash is the double
SHA-256 of the BIP143 preimage. -/
theorem witnessV0_eq_digest (scriptCode : List UInt8) (amount : UInt64) (tx : Tx)
    {index : Nat} (hashType : UInt32) (h : index < tx.body.inputs.val.length) :
    witnessV0 scriptCode amount tx index hashType =
      digest (witnessV0Preimage scriptCode amount tx.body index hashType) := by
  simp [witnessV0, witnessV0Body, h]

/-- For the input at `index`, the BIP143 preimage is the version,
`hashPrevouts`, `hashSequence`, the input's outpoint, the CompactSize-prefixed
script code, the amount, the input's sequence, `hashOutputs`, the lock time,
and the hash type, in that order. -/
theorem witnessV0Preimage_eq (scriptCode : List UInt8) (amount : UInt64) (body : TxBody)
    {index : Nat} (hashType : UInt32) {input : TxIn} (h : body.inputs.val[index]? = some input) :
    witnessV0Preimage scriptCode amount body index hashType =
      Codec.encode body.version ++ hashPrevouts (inputCommitments body) hashType ++
        hashSequence (inputCommitments body) hashType ++ Codec.encode input.prevout ++
        serializeScriptCode scriptCode ++ Codec.encode amount ++ Codec.encode input.sequence ++
        hashOutputs body.outputs.val index hashType ++ Codec.encode body.lockTime ++
        Codec.encode hashType := by
  simp [witnessV0Preimage, inputCommitments_getElem?, h]

/-! ## What the BIP143 digest commits to -/

/-- Two transactions whose bodies agree except possibly in `scriptSig`s — and
whatever witnesses they carry — have the same BIP143 signature hash: equal
version, lock time, outputs, and input outpoints and sequences suffice. -/
theorem witnessV0_eq_of_inputCommitments (scriptCode : List UInt8) (amount : UInt64)
    {tx₁ tx₂ : Tx} (index : Nat) (hashType : UInt32)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (houtputs : tx₁.body.outputs = tx₂.body.outputs)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    witnessV0 scriptCode amount tx₁ index hashType =
      witnessV0 scriptCode amount tx₂ index hashType := by
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  simp only [witnessV0, witnessV0Body, witnessV0Preimage, hversion, hinputs, houtputs,
    hlockTime, hlen]

/-- Under `SIGHASH_ANYONECANPAY`, two transactions agreeing on version, lock
time and outputs, and whose inputs at the signed index exist with equal
outpoints and sequences, have the same BIP143 signature hash — whatever their
other inputs are, and however many there are. -/
theorem witnessV0_anyoneCanPay_eq (scriptCode : List UInt8) (amount : UInt64) {tx₁ tx₂ : Tx}
    {index : Nat} {hashType : UInt32} {input₁ input₂ : TxIn}
    (hacp : anyoneCanPay hashType = true)
    (h₁ : tx₁.body.inputs.val[index]? = some input₁)
    (h₂ : tx₂.body.inputs.val[index]? = some input₂)
    (hprevout : input₁.prevout = input₂.prevout) (hsequence : input₁.sequence = input₂.sequence)
    (hversion : tx₁.body.version = tx₂.body.version)
    (houtputs : tx₁.body.outputs = tx₂.body.outputs)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    witnessV0 scriptCode amount tx₁ index hashType =
      witnessV0 scriptCode amount tx₂ index hashType := by
  have hlt₁ : index < tx₁.body.inputs.val.length := (List.getElem?_eq_some_iff.mp h₁).1
  have hlt₂ : index < tx₂.body.inputs.val.length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [witnessV0_eq_digest _ _ _ _ hlt₁, witnessV0_eq_digest _ _ _ _ hlt₂,
    witnessV0Preimage_eq _ _ _ _ h₁, witnessV0Preimage_eq _ _ _ _ h₂]
  simp [hashPrevouts, hashSequence, hacp, hprevout, hsequence, hversion, houtputs, hlockTime]

/-- Under `SIGHASH_NONE`, two transactions agreeing on version, lock time and
input outpoints and sequences have the same BIP143 signature hash, whatever
their outputs. -/
theorem witnessV0_none_eq (scriptCode : List UInt8) (amount : UInt64) {tx₁ tx₂ : Tx}
    (index : Nat) {hashType : UInt32} (hnone : isNone hashType = true)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    witnessV0 scriptCode amount tx₁ index hashType =
      witnessV0 scriptCode amount tx₂ index hashType := by
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  have hsingle : isSingle hashType = false := by
    simp only [isNone, isSingle, beq_iff_eq] at hnone ⊢
    simp [hnone]
  simp [witnessV0, witnessV0Body, witnessV0Preimage, hashOutputs, hnone, hsingle, hversion,
    hinputs, hlockTime, hlen]

/-- Under `SIGHASH_SINGLE`, two transactions agreeing on version, lock time,
input outpoints and sequences, and on what (if anything) sits at the signed
output index have the same BIP143 signature hash, whatever their other
outputs. -/
theorem witnessV0_single_eq (scriptCode : List UInt8) (amount : UInt64) {tx₁ tx₂ : Tx}
    {index : Nat} {hashType : UInt32} (hsingle : isSingle hashType = true)
    (houtput : tx₁.body.outputs.val[index]? = tx₂.body.outputs.val[index]?)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    witnessV0 scriptCode amount tx₁ index hashType =
      witnessV0 scriptCode amount tx₂ index hashType := by
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  simp only [witnessV0, witnessV0Body, witnessV0Preimage, hashOutputs, hsingle, houtput,
    hversion, hinputs, hlockTime, hlen, ite_true]

end BtcVerified.Script.Sighash
