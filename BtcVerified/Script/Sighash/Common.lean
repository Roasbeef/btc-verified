import BtcVerified.Transaction.TxBody
import BtcVerified.Crypto.Sha256
import BtcVerified.Crypto.Hash256
/-!
  # Shared signature-hash vocabulary

  The legacy (`Sighash.Legacy`) and BIP143 (`Sighash.WitnessV0`) digests read
  the same four facts out of a 32-bit hash type: the base type in the low five
  bits (`hashType &&& 0x1f`, where 2 is `SIGHASH_NONE` and 3 is
  `SIGHASH_SINGLE`; every other value behaves as `SIGHASH_ALL`) and the
  `SIGHASH_ANYONECANPAY` bit `0x80`. Both digests are double SHA-256 of a
  preimage, both serialize a script code with a CompactSize length prefix, and
  both see a transaction input only through its outpoint and sequence number.
  Those shared pieces live here.

  `Sighash.one` is the 32-byte value `01 00 … 00` — Bitcoin Core's
  `uint256::ONE` in its internal little-endian byte order — that the legacy
  algorithm returns instead of a digest for the `SIGHASH_SINGLE` bug case.

  Checked claims:

  * `serializeScriptCode_eq_encode`: the script-code serialization of a
    `Script`'s bytes is exactly that `Script`'s wire encoding.
  * `one_bytes`: `Sighash.one` is the byte `0x01` followed by 31 zero bytes.
-/

namespace BtcVerified.Script.Sighash

open BtcVerified.Serialize

/-- The base signature-hash type: the low five bits of the hash type. -/
def baseType (hashType : UInt32) : UInt32 := hashType &&& 0x1f

/-- Whether the hash type selects `SIGHASH_NONE` (base type 2): commit to no
outputs. -/
def isNone (hashType : UInt32) : Bool := baseType hashType == 2

/-- Whether the hash type selects `SIGHASH_SINGLE` (base type 3): commit to
the output at the signed input's index. -/
def isSingle (hashType : UInt32) : Bool := baseType hashType == 3

/-- Whether the hash type carries `SIGHASH_ANYONECANPAY` (bit `0x80`): commit
to the signed input alone. -/
def anyoneCanPay (hashType : UInt32) : Bool := hashType &&& 0x80 != 0

/-- The signature hash of a preimage: its double SHA-256, as a 32-byte hash. -/
def digest (preimage : List UInt8) : Hash256 :=
  ⟨Sha256.sha256d preimage, Sha256.sha256d_length _⟩

/-- Bitcoin Core's `uint256::ONE` as raw bytes (`01` then 31 zero bytes): the
value legacy signature hashing returns in place of a digest when it has no
output to pair with a `SIGHASH_SINGLE` input. -/
def one : Hash256 := 1

/-- `Sighash.one` is the byte `0x01` followed by 31 zero bytes. -/
theorem one_bytes : one.bytes = 1 :: List.replicate 31 0 := by
  decide

/-- The empty script, serialized in place of every unsigned input's
`scriptSig`. -/
def emptyScript : Script := ⟨⟨[], by simp⟩⟩

/-- A script code as it is serialized inside a signature-hash preimage: its
CompactSize byte count, then its bytes. -/
def serializeScriptCode (code : List UInt8) : List UInt8 :=
  CompactSize.encode (UInt64.ofNat code.length) ++ code

/-- Serializing the bytes of a `Script` as a script code yields exactly the
wire encoding of that `Script`. -/
theorem serializeScriptCode_eq_encode (s : Script) :
    serializeScriptCode s.code.val = Codec.encode s := by
  change _ = encodeCountedList s.code
  simp [serializeScriptCode, encodeCountedList, Packed.encodeElems_uint8]

/-- What a signature hash commits to of each input: its outpoint and its
sequence number, in input order. Neither digest reads an input's `scriptSig`
or witness. -/
def inputCommitments (body : TxBody) : List (OutPoint × UInt32) :=
  body.inputs.val.map fun input => (input.prevout, input.sequence)

/-- The commitment of the input at an index is that input's outpoint and
sequence number, and is absent exactly when the input is. -/
theorem inputCommitments_getElem? (body : TxBody) (index : Nat) :
    (inputCommitments body)[index]? =
      (body.inputs.val[index]?).map fun input => (input.prevout, input.sequence) := by
  simp [inputCommitments]

/-- There is one input commitment per input. -/
theorem inputCommitments_length (body : TxBody) :
    (inputCommitments body).length = body.inputs.val.length := by
  simp [inputCommitments]

end BtcVerified.Script.Sighash
