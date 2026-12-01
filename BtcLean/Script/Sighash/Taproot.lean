import BtcLean.Script.Sighash.Common
import BtcLean.Script.Sighash.ScriptPathExtension
import BtcLean.Crypto.Secp256k1.TaggedHash
import BtcLean.Transaction.Tx
/-!
  # The BIP341 signature message (Taproot sighash)

  BIP341 ("Common signature message") defines what a Taproot signature
  commits to, `SigMsg(hash_type, ext_flag)`, field by field:

  1. `hash_type` (1 byte);
  2. `nVersion` (4 bytes LE), `nLockTime` (4 bytes LE);
  3. unless `SIGHASH_ANYONECANPAY`: `sha_prevouts` (SHA-256 of every input's
     outpoint), `sha_amounts` (of every spent output's 8-byte amount),
     `sha_scriptpubkeys` (of every spent output's CompactSize-prefixed
     `scriptPubKey`) and `sha_sequences` (of every input's sequence);
  4. unless the output type `hash_type & 3` is `SIGHASH_NONE` (2) or
     `SIGHASH_SINGLE` (3): `sha_outputs` (SHA-256 of every output);
  5. `spend_type = 2 ⋅ ext_flag + annex_present` (1 byte);
  6. under `SIGHASH_ANYONECANPAY`: the signed input's outpoint, its spent
     output's amount and `scriptPubKey`, and its sequence; otherwise
     `input_index` (4 bytes LE);
  7. if an annex is present: `sha_annex`, the SHA-256 of the
     CompactSize-prefixed annex (its leading `0x50` included);
  8. under `SIGHASH_SINGLE`: `sha_single_output`, the SHA-256 of the output
     at the signed index.

  Every hash here is a *single* SHA-256, unlike BIP143's double hashes. The
  signature hash is `hash_TapSighash(0x00 ‖ SigMsg ‖ ext)`: the leading epoch
  byte `0x00`, then for a Tapscript (BIP342) signature the 37-byte extension
  `tapleaf_hash ‖ key_version ‖ codesep_pos` with `ext_flag = 1`; a key-path
  signature has `ext_flag = 0` and no extension.

  BIP341 makes the message undefined — the signature check fails — when the
  hash type is not one of `0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83`, or when
  `SIGHASH_SINGLE` has no output at the signed index. Here the message is
  also `none` when the index names no input or the spent outputs do not line
  up one-for-one with the inputs, which consensus excludes before any
  signature is checked. `hash_type = 0` (`SIGHASH_DEFAULT`) has output type
  0 and no `ANYONECANPAY` bit, so it commits exactly like `SIGHASH_ALL`, with
  only the `hash_type` byte itself differing.

  Spent outputs are passed as `List TxOut` in input order; a consensus caller
  holding `List Coin` passes `coins.map Coin.output`. The annex is passed
  already detected (`Script.Taproot.annex?`), as its full byte string.

  Mapping a 64- or 65-byte signature to a hash type (a 65-byte signature with
  trailing `0x00` is invalid) belongs to the signature checker, not here.

  Checked claims:

  * `taproot_eq_none_of_isValidHashType_eq_false`: an invalid hash type has
    no signature hash.
  * `taproot_eq_none_of_single_of_length_le`: `SIGHASH_SINGLE` without an
    output at the signed index has no signature hash.
  * `taproot_eq_none_of_length_le_index`,
    `taproot_eq_none_of_spentOutputs_length_ne`: an index without an input,
    or a spent-output list of the wrong length, has no signature hash.
  * `taproot_eq_some`: otherwise the signature hash is the `TapSighash`
    tagged hash of `0x00 ‖ SigMsg ‖ ext`, and `sigMsg_eq_some` spells out
    `SigMsg` field by field.
  * `taproot_anyoneCanPay_eq`: under `SIGHASH_ANYONECANPAY` the signature
    hash does not depend on the other inputs, nor on their spent outputs'
    amounts and scripts, nor on how many inputs there are.
  * `taproot_none_eq`: under `SIGHASH_NONE` the signature hash does not
    depend on the outputs.
  * `sigMsg_default_all`, `preimage_default_eq_set`: `SIGHASH_DEFAULT` and
    `SIGHASH_ALL` messages are both defined or both undefined, and differ
    only in the `hash_type` byte.
  * `taproot_eq_of_body_eq`: the signature hash depends on the transaction
    only through its witness-free body, so it is the same before and after
    witnesses are attached.
-/

namespace BtcLean.Script.Sighash

open BtcLean.Serialize

namespace Taproot

/-- Whether a hash type is one BIP341 defines: `0x00`–`0x03` or
`0x81`–`0x83`. -/
def isValidHashType (hashType : UInt8) : Bool :=
  hashType == 0x00 || hashType == 0x01 || hashType == 0x02 || hashType == 0x03 ||
    hashType == 0x81 || hashType == 0x82 || hashType == 0x83

/-- Whether the hash type carries `SIGHASH_ANYONECANPAY` (bit `0x80`). -/
def anyoneCanPay (hashType : UInt8) : Bool := hashType &&& 0x80 == 0x80

/-- Whether the output type `hash_type & 3` is `SIGHASH_NONE`. -/
def isNone (hashType : UInt8) : Bool := hashType &&& 3 == 2

/-- Whether the output type `hash_type & 3` is `SIGHASH_SINGLE`. -/
def isSingle (hashType : UInt8) : Bool := hashType &&& 3 == 3

/-- `sha_prevouts`: the SHA-256 of every input's serialized outpoint. -/
def shaPrevouts (inputs : List (OutPoint × UInt32)) : List UInt8 :=
  Sha256.sha256 (encodeElems (inputs.map Prod.fst))

/-- `sha_amounts`: the SHA-256 of every spent output's 8-byte LE amount. -/
def shaAmounts (spentOutputs : List TxOut) : List UInt8 :=
  Sha256.sha256 (encodeElems (spentOutputs.map TxOut.value))

/-- `sha_scriptpubkeys`: the SHA-256 of every spent output's
CompactSize-prefixed `scriptPubKey`. -/
def shaScriptPubKeys (spentOutputs : List TxOut) : List UInt8 :=
  Sha256.sha256 (encodeElems (spentOutputs.map TxOut.scriptPubKey))

/-- `sha_sequences`: the SHA-256 of every input's 4-byte LE sequence. -/
def shaSequences (inputs : List (OutPoint × UInt32)) : List UInt8 :=
  Sha256.sha256 (encodeElems (inputs.map Prod.snd))

/-- `sha_outputs`: the SHA-256 of every serialized output. -/
def shaOutputs (outputs : List TxOut) : List UInt8 :=
  Sha256.sha256 (encodeElems outputs)

/-- `sha_annex`: the SHA-256 of the annex, CompactSize-prefixed. -/
def shaAnnex (annex : List UInt8) : List UInt8 :=
  Sha256.sha256 (serializeScriptCode annex)

/-- `sha_single_output`: the SHA-256 of the output at the signed index, or
nothing if there is none (a case `sigMsg` excludes beforehand). -/
def shaSingleOutput (outputs : List TxOut) (index : Nat) : List UInt8 :=
  match outputs[index]? with
  | some output => Sha256.sha256 (Codec.encode output)
  | none => []

/-- `SigMsg` after its leading `hash_type` byte, for the input at `index`
with outpoint and sequence `input` spending `spentOutput`: every field of
BIP341's common signature message from `nVersion` on. -/
def sigMsgFields (body : TxBody) (spentOutputs : List TxOut) (index : Nat)
    (input : OutPoint × UInt32) (spentOutput : TxOut) (hashType : UInt8)
    (annex : Option (List UInt8)) (extFlag : UInt8) : List UInt8 :=
  let inputs := inputCommitments body
  Codec.encode body.version ++ Codec.encode body.lockTime ++
    (if anyoneCanPay hashType then []
     else shaPrevouts inputs ++ shaAmounts spentOutputs ++ shaScriptPubKeys spentOutputs ++
       shaSequences inputs) ++
    (if isNone hashType || isSingle hashType then [] else shaOutputs body.outputs.val) ++
    (extFlag * 2 + (if annex.isSome then 1 else 0)) ::
    ((if anyoneCanPay hashType then
        Codec.encode input.1 ++ Codec.encode spentOutput.value ++
          Codec.encode spentOutput.scriptPubKey ++ Codec.encode input.2
      else Codec.encode (UInt32.ofNat index)) ++
    (match annex with
     | some a => shaAnnex a
     | none => []) ++
    (if isSingle hashType then shaSingleOutput body.outputs.val index else []))

/-- The conditions under which BIP341 defines a signature message: a valid
hash type, one spent output per input, and under `SIGHASH_SINGLE` an output at
the signed index. -/
def MessageDefined (body : TxBody) (spentOutputs : List TxOut) (index : Nat)
    (hashType : UInt8) : Prop :=
  isValidHashType hashType = true ∧ spentOutputs.length = body.inputs.val.length ∧
    (isSingle hashType = true → index < body.outputs.val.length)

/-- Whether the signature message is defined is decidable. -/
instance instDecidableMessageDefined (body : TxBody) (spentOutputs : List TxOut) (index : Nat)
    (hashType : UInt8) : Decidable (MessageDefined body spentOutputs index hashType) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- BIP341 `SigMsg(hash_type, ext_flag)` for the input at `index`, given every
spent output in input order and the input's annex if it has one; `none` where
BIP341 leaves the message undefined or no input is at `index`. -/
def sigMsg (tx : Tx) (index : Nat) (spentOutputs : List TxOut) (hashType : UInt8)
    (annex : Option (List UInt8)) (extFlag : UInt8) : Option (List UInt8) :=
  if MessageDefined tx.body spentOutputs index hashType then
    match (inputCommitments tx.body)[index]?, spentOutputs[index]? with
    | some input, some spentOutput =>
      some (hashType ::
        sigMsgFields tx.body spentOutputs index input spentOutput hashType annex extFlag)
    | _, _ => none
  else none

/-- The bytes `TapSighash` hashes: the epoch byte `0x00`, `SigMsg` with
`ext_flag` 1 exactly when a BIP342 extension is given, and that extension. -/
def preimage (tx : Tx) (index : Nat) (spentOutputs : List TxOut) (hashType : UInt8)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : Option (List UInt8) :=
  (sigMsg tx index spentOutputs hashType annex (if ext.isSome then 1 else 0)).map fun msg =>
    0x00 :: (msg ++ match ext with
      | some e => e.encode
      | none => [])

end Taproot

open Taproot in
/-- The BIP341/BIP342 Taproot signature hash of the input at `index` of `tx`,
spending `spentOutputs` (all of the transaction's spent outputs, in input
order) under `hashType`, with the input's annex and, for a Tapscript
signature, the BIP342 extension: `hash_TapSighash(0x00 ‖ SigMsg ‖ ext)`, or
`none` where the message is undefined. -/
def taproot (spentOutputs : List TxOut) (tx : Tx) (index : Nat) (hashType : UInt8)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : Option Hash256 :=
  (preimage tx index spentOutputs hashType annex ext).map fun bytes =>
    ⟨Secp256k1.taggedHash "TapSighash" bytes, Secp256k1.taggedHash_length _ _⟩

namespace Taproot

/-! ## When the message is undefined -/

/-- If the message is undefined, so is the signature hash. -/
theorem taproot_eq_none_of_not_messageDefined {spentOutputs : List TxOut} {tx : Tx}
    {index : Nat} {hashType : UInt8} (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (h : ¬ MessageDefined tx.body spentOutputs index hashType) :
    taproot spentOutputs tx index hashType annex ext = none := by
  simp [taproot, preimage, sigMsg, h]

/-- A hash type outside `0x00`–`0x03`, `0x81`–`0x83` has no Taproot
signature hash. -/
theorem taproot_eq_none_of_isValidHashType_eq_false (spentOutputs : List TxOut) (tx : Tx)
    (index : Nat) {hashType : UInt8} (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (h : isValidHashType hashType = false) :
    taproot spentOutputs tx index hashType annex ext = none :=
  taproot_eq_none_of_not_messageDefined _ _ fun hd => by simp [hd.1] at h

/-- Under `SIGHASH_SINGLE`, an index with no corresponding output has no
Taproot signature hash. -/
theorem taproot_eq_none_of_single_of_length_le (spentOutputs : List TxOut) {tx : Tx}
    {index : Nat} {hashType : UInt8} (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (hsingle : isSingle hashType = true)
    (h : tx.body.outputs.val.length ≤ index) :
    taproot spentOutputs tx index hashType annex ext = none :=
  taproot_eq_none_of_not_messageDefined _ _ fun hd => by have := hd.2.2 hsingle; omega

/-- A spent-output list whose length differs from the number of inputs has
no Taproot signature hash. -/
theorem taproot_eq_none_of_spentOutputs_length_ne {spentOutputs : List TxOut} {tx : Tx}
    (index : Nat) (hashType : UInt8) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (h : spentOutputs.length ≠ tx.body.inputs.val.length) :
    taproot spentOutputs tx index hashType annex ext = none :=
  taproot_eq_none_of_not_messageDefined _ _ fun hd => h hd.2.1

/-- An index naming no input has no Taproot signature hash. -/
theorem taproot_eq_none_of_length_le_index (spentOutputs : List TxOut) {tx : Tx}
    {index : Nat} (hashType : UInt8) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (h : tx.body.inputs.val.length ≤ index) :
    taproot spentOutputs tx index hashType annex ext = none := by
  have hnone : (inputCommitments tx.body)[index]? = none := by
    simp [inputCommitments_getElem?, List.getElem?_eq_none h]
  simp only [taproot, preimage, sigMsg, hnone]
  split_ifs <;> simp

/-! ## The message when defined -/

/-- When the message is defined and `index` names an input with outpoint and
sequence `input` spending `spentOutput`, `SigMsg` is the hash type followed by
`sigMsgFields`. -/
theorem sigMsg_eq_some {tx : Tx} {index : Nat} {spentOutputs : List TxOut} {hashType : UInt8}
    (annex : Option (List UInt8)) (extFlag : UInt8) {input : OutPoint × UInt32}
    {spentOutput : TxOut} (hd : MessageDefined tx.body spentOutputs index hashType)
    (hinput : (inputCommitments tx.body)[index]? = some input)
    (hspent : spentOutputs[index]? = some spentOutput) :
    sigMsg tx index spentOutputs hashType annex extFlag =
      some (hashType ::
        sigMsgFields tx.body spentOutputs index input spentOutput hashType annex extFlag) := by
  simp [sigMsg, hd, hinput, hspent]

/-- When the message is defined for an input, the Taproot signature hash is
the `TapSighash` tagged hash of the epoch byte `0x00`, the message (with
`ext_flag` 1 exactly when an extension is given) and the extension. -/
theorem taproot_eq_some {tx : Tx} {index : Nat} {spentOutputs : List TxOut} {hashType : UInt8}
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) {input : OutPoint × UInt32}
    {spentOutput : TxOut} (hd : MessageDefined tx.body spentOutputs index hashType)
    (hinput : (inputCommitments tx.body)[index]? = some input)
    (hspent : spentOutputs[index]? = some spentOutput) :
    (taproot spentOutputs tx index hashType annex ext).map Hash256.bytes =
      some (Secp256k1.taggedHash "TapSighash"
        (0x00 :: (hashType :: sigMsgFields tx.body spentOutputs index input spentOutput hashType
          annex (if ext.isSome then 1 else 0) ++ match ext with
            | some e => e.encode
            | none => []))) := by
  simp [taproot, preimage, sigMsg_eq_some _ _ hd hinput hspent]

/-! ## What the message commits to -/

/-- Under `SIGHASH_ANYONECANPAY`, two transactions (each with one spent
output per input) that agree on version, lock time and outputs, and on the
outpoint, sequence and spent output of the input at the signed index, have
the same signature message — whatever their other inputs and spent outputs
are, and however many there are. -/
theorem sigMsg_anyoneCanPay_eq {tx₁ tx₂ : Tx} {spentOutputs₁ spentOutputs₂ : List TxOut}
    {index : Nat} {hashType : UInt8} (annex : Option (List UInt8)) (extFlag : UInt8)
    (hacp : anyoneCanPay hashType = true)
    (hlen₁ : spentOutputs₁.length = tx₁.body.inputs.val.length)
    (hlen₂ : spentOutputs₂.length = tx₂.body.inputs.val.length)
    (hinput : (inputCommitments tx₁.body)[index]? = (inputCommitments tx₂.body)[index]?)
    (hspent : spentOutputs₁[index]? = spentOutputs₂[index]?)
    (hversion : tx₁.body.version = tx₂.body.version)
    (houtputs : tx₁.body.outputs = tx₂.body.outputs)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    sigMsg tx₁ index spentOutputs₁ hashType annex extFlag =
      sigMsg tx₂ index spentOutputs₂ hashType annex extFlag := by
  have hdef : MessageDefined tx₁.body spentOutputs₁ index hashType ↔
      MessageDefined tx₂.body spentOutputs₂ index hashType := by
    simp [MessageDefined, hlen₁, hlen₂, houtputs]
  unfold sigMsg
  rw [← hinput, ← hspent]
  by_cases hd : MessageDefined tx₁.body spentOutputs₁ index hashType
  · rw [ite_eq_left hd, ite_eq_left (hdef.mp hd)]
    split
    · simp [sigMsgFields, hacp, hversion, houtputs, hlockTime]
    · rfl
  · rw [ite_eq_right hd, ite_eq_right (mt hdef.mpr hd)]

/-- Under `SIGHASH_ANYONECANPAY`, the Taproot signature hash of the signed
input does not depend on the other inputs or their spent outputs: two
transactions (each with one spent output per input) agreeing on version, lock
time, outputs, and on the signed input's outpoint, sequence and spent output
have the same signature hash. -/
theorem taproot_anyoneCanPay_eq {tx₁ tx₂ : Tx} {spentOutputs₁ spentOutputs₂ : List TxOut}
    {index : Nat} {hashType : UInt8} (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (hacp : anyoneCanPay hashType = true)
    (hlen₁ : spentOutputs₁.length = tx₁.body.inputs.val.length)
    (hlen₂ : spentOutputs₂.length = tx₂.body.inputs.val.length)
    (hinput : (inputCommitments tx₁.body)[index]? = (inputCommitments tx₂.body)[index]?)
    (hspent : spentOutputs₁[index]? = spentOutputs₂[index]?)
    (hversion : tx₁.body.version = tx₂.body.version)
    (houtputs : tx₁.body.outputs = tx₂.body.outputs)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    taproot spentOutputs₁ tx₁ index hashType annex ext =
      taproot spentOutputs₂ tx₂ index hashType annex ext := by
  simp only [taproot, preimage, sigMsg_anyoneCanPay_eq annex _ hacp hlen₁ hlen₂ hinput hspent
    hversion houtputs hlockTime]

/-- Under `SIGHASH_NONE`, two transactions agreeing on version, lock time,
and every input's outpoint and sequence have the same signature message for
the same spent outputs, whatever their outputs. -/
theorem sigMsg_none_eq {tx₁ tx₂ : Tx} (spentOutputs : List TxOut) (index : Nat)
    {hashType : UInt8} (annex : Option (List UInt8)) (extFlag : UInt8)
    (hnone : isNone hashType = true)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    sigMsg tx₁ index spentOutputs hashType annex extFlag =
      sigMsg tx₂ index spentOutputs hashType annex extFlag := by
  have hsingle : isSingle hashType = false := by
    simp only [isNone, isSingle, beq_iff_eq] at hnone ⊢
    simp [hnone]
  have hlen : tx₁.body.inputs.val.length = tx₂.body.inputs.val.length := by
    rw [← inputCommitments_length, hinputs, inputCommitments_length]
  have hdef : MessageDefined tx₁.body spentOutputs index hashType ↔
      MessageDefined tx₂.body spentOutputs index hashType := by
    simp [MessageDefined, hlen, hsingle]
  unfold sigMsg
  rw [← hinputs]
  by_cases hd : MessageDefined tx₁.body spentOutputs index hashType
  · rw [ite_eq_left hd, ite_eq_left (hdef.mp hd)]
    split
    · simp [sigMsgFields, hnone, hsingle, hversion, hlockTime, hinputs]
    · rfl
  · rw [ite_eq_right hd, ite_eq_right (mt hdef.mpr hd)]

/-- Under `SIGHASH_NONE`, the Taproot signature hash does not depend on the
transaction's outputs: two transactions agreeing on version, lock time, and
every input's outpoint and sequence have the same signature hash for the same
spent outputs. -/
theorem taproot_none_eq {tx₁ tx₂ : Tx} (spentOutputs : List TxOut) (index : Nat)
    {hashType : UInt8} (annex : Option (List UInt8)) (ext : Option ScriptPathExtension)
    (hnone : isNone hashType = true)
    (hinputs : inputCommitments tx₁.body = inputCommitments tx₂.body)
    (hversion : tx₁.body.version = tx₂.body.version)
    (hlockTime : tx₁.body.lockTime = tx₂.body.lockTime) :
    taproot spentOutputs tx₁ index hashType annex ext =
      taproot spentOutputs tx₂ index hashType annex ext := by
  simp only [taproot, preimage,
    sigMsg_none_eq spentOutputs index annex _ hnone hinputs hversion hlockTime]

/-! ## `SIGHASH_DEFAULT` behaves as `SIGHASH_ALL` -/

/-- `SIGHASH_DEFAULT` (0) and `SIGHASH_ALL` (1) commit to the same fields
after the hash-type byte. -/
theorem sigMsgFields_default (body : TxBody) (spentOutputs : List TxOut) (index : Nat)
    (input : OutPoint × UInt32) (spentOutput : TxOut) (annex : Option (List UInt8))
    (extFlag : UInt8) :
    sigMsgFields body spentOutputs index input spentOutput 0 annex extFlag =
      sigMsgFields body spentOutputs index input spentOutput 1 annex extFlag := by
  have h₀ : anyoneCanPay 0 = false ∧ isNone 0 = false ∧ isSingle 0 = false := by decide
  have h₁ : anyoneCanPay 1 = false ∧ isNone 1 = false ∧ isSingle 1 = false := by decide
  simp [sigMsgFields, h₀, h₁]

/-- The `SIGHASH_DEFAULT` (0) and `SIGHASH_ALL` (1) signature messages are
both undefined or both defined, and then consist of the hash-type byte (0
resp. 1) followed by one and the same byte string. -/
theorem sigMsg_default_all (tx : Tx) (index : Nat) (spentOutputs : List TxOut)
    (annex : Option (List UInt8)) (extFlag : UInt8) :
    ∃ fields : Option (List UInt8),
      sigMsg tx index spentOutputs 0 annex extFlag = fields.map (List.cons 0) ∧
        sigMsg tx index spentOutputs 1 annex extFlag = fields.map (List.cons 1) := by
  have hdef : MessageDefined tx.body spentOutputs index 0 ↔
      MessageDefined tx.body spentOutputs index 1 := by
    have : isValidHashType 0 = true ∧ isValidHashType 1 = true ∧
      isSingle 0 = false ∧ isSingle 1 = false := by decide
    simp [MessageDefined, this]
  unfold sigMsg
  by_cases hd : MessageDefined tx.body spentOutputs index 1
  · rw [ite_eq_left (hdef.mpr hd), ite_eq_left hd]
    split
    · rename_i input spentOutput _ _
      exact ⟨some (sigMsgFields tx.body spentOutputs index input spentOutput 1 annex extFlag),
        by rw [sigMsgFields_default]; rfl, rfl⟩
    · exact ⟨none, rfl, rfl⟩
  · rw [ite_eq_right (mt hdef.mp hd), ite_eq_right hd]
    exact ⟨none, rfl, rfl⟩

/-- The bytes hashed for `SIGHASH_DEFAULT` (0) are those hashed for
`SIGHASH_ALL` (1) with the hash-type byte — position 1, after the epoch
byte — set to 0, and one is defined exactly when the other is. -/
theorem preimage_default_eq_set (tx : Tx) (index : Nat) (spentOutputs : List TxOut)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) :
    preimage tx index spentOutputs 0 annex ext =
      (preimage tx index spentOutputs 1 annex ext).map (·.set 1 0) := by
  obtain ⟨fields, h₀, h₁⟩ := sigMsg_default_all tx index spentOutputs annex
    (if ext.isSome then 1 else 0)
  rcases fields with _ | fields <;> simp [preimage, h₀, h₁]

/-- Two transactions with the same witness-free body have the same Taproot
signature hash for every input, hash type, annex and extension: witnesses
are never signed. -/
theorem taproot_eq_of_body_eq {tx₁ tx₂ : Tx} (h : tx₁.body = tx₂.body)
    (spentOutputs : List TxOut) (index : Nat) (hashType : UInt8) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) :
    Sighash.taproot spentOutputs tx₁ index hashType annex ext =
      Sighash.taproot spentOutputs tx₂ index hashType annex ext := by
  simp only [Sighash.taproot, preimage, sigMsg, h]

end Taproot

end BtcLean.Script.Sighash
