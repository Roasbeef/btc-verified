import BtcVerified.Crypto.Hash256
/-!
  # The BIP342 signature-message extension

  A Tapscript signature (BIP342, "Signature validation") commits to three
  facts beyond BIP341's common signature message, appended after it with
  `ext_flag = 1`:

  * `tapleaf_hash` — the `TapLeaf` hash of the executing leaf (32 bytes);
  * `key_version` — one byte, `0x00` for the BIP340 keys BIP342 defines;
  * `codesep_pos` — the opcode position of the last executed
    `OP_CODESEPARATOR` (see `Script.CodeSeparator.tapPosition`), or
    `0xffffffff` when none has executed (4 bytes LE).

  This module only carries the three values and their serialization; the
  message itself is `Sighash.Taproot`.

  Checked claims:

  * `ScriptPathExtension.encode_length`: the extension serializes to 37
    bytes.
-/

namespace BtcVerified.Script.Sighash

open BtcVerified.Serialize

/-- The BIP342 extension a Tapscript signature message carries
(`ext_flag = 1`). -/
structure ScriptPathExtension where
  /-- The `TapLeaf` hash of the leaf being executed. -/
  tapleafHash : Hash256
  /-- The public-key version; `0` for BIP342's 32-byte BIP340 keys. -/
  keyVersion : UInt8 := 0
  /-- The opcode position of the last executed `OP_CODESEPARATOR`, or
  `0xffffffff` if none was executed. -/
  codeSeparatorPosition : UInt32 := 0xffffffff
  deriving DecidableEq

namespace ScriptPathExtension

/-- The `codesep_pos` value committed when no `OP_CODESEPARATOR` has
executed. -/
def noCodeSeparator : UInt32 := 0xffffffff

/-- The extension as BIP342 appends it to the signature message:
`tapleaf_hash ‖ key_version ‖ codesep_pos` (the last as 4 bytes LE). -/
def encode (ext : ScriptPathExtension) : List UInt8 :=
  ext.tapleafHash.bytes ++ ext.keyVersion :: Codec.encode ext.codeSeparatorPosition

/-- The serialized extension is 37 bytes: 32 of leaf hash, 1 of key version
and 4 of code-separator position. -/
theorem encode_length (ext : ScriptPathExtension) : ext.encode.length = 37 := by
  have h₁ := ext.tapleafHash.length_val
  have h₂ : (Codec.encode ext.codeSeparatorPosition).length = 4 := by
    simp [Codec.encode, encodeBitVecLE_length]
  simp only [encode, List.length_append, List.length_cons, Hash256.bytes, h₁, h₂]

end ScriptPathExtension

end BtcVerified.Script.Sighash
