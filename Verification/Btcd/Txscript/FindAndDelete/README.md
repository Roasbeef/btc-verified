# Signature removal: the Go triples

Perennial triples for the fork's `findanddelete.go` and the
`OP_CODESEPARATOR` removal in `script.go` (commit `bfb9708`), against the Lean
`findAndDelete` of `BtcVerified/Script/Interpreter/FindAndDelete.lean` and
`Sighash.removeCodeSeparators`. Finding numbers are those of the
[findings register](../../findings.md).

| Module | Content |
| --- | --- |
| `Spec.lean` | The Lean rule restated over the fork's indices: `opEnd`, `afterDrop`. |
| `PushEncoding.lean` | `pushEncoding`. |
| `OpEnd.lean` | `scriptOpEnd`. |
| `Delete.lean` | `findAndDelete`, `removeSignature`. |
| `RemoveOpcode.lean` | `removeOpcodeRaw`. |
| `Audit.lean` | Axiom audit. |

Checked claims:

* `wpPushEncoding`: the translated `pushEncoding` returns a fresh slice
  holding the Lean `pushEncoding` of the data. It assumes the data is shorter
  than `2 ^ 63 - 5` bytes.
* `wpScriptOpEnd`: the translated `scriptOpEnd` returns `opEndWord`, the end
  of the token `Token.read` reads at `pc`, for every script and every
  `pc ≥ 0`.
* `wpFindAndDelete`: the translated `findAndDelete` returns the Lean
  `findAndDelete` of the script and pattern, owned as `ownFindAndDelete` (the
  script slice itself when nothing is removed, otherwise a fresh slice). It
  assumes `BytesEqualContract` (`bytes.Equal` returns whether the slices are
  equal).
* `wpRemoveSignature`: the translated `removeSignature` returns the Lean
  `findAndDelete` of the script code with `pushEncoding sig`, and the flag
  that the result differs from the script code. It assumes
  `BytesEqualContract` and a signature shorter than `2 ^ 63 - 5` bytes.
* `wpRemoveOpcodeRaw`: `removeOpcodeRaw(script, OP_CODESEPARATOR)` returns
  `removeCodeSeparators` of the script. It assumes the script tokenizes, is
  shorter than `2 ^ 31` bytes, the opcode table (`isOpcodeTable`) and the
  `LittleEndian.Uint16` and `Uint32` specifications.
* `deleteInv_init`, `DeleteInv.remove`, `DeleteInv.keep`, `DeleteInv.finish`:
  the loop invariant of `findAndDelete` and its steps.

Why it matters: legacy `OP_CHECKSIG` and `OP_CHECKMULTISIG` hash the script
code with the signature removed, and the legacy hash removes
`OP_CODESEPARATOR` first. These triples show the fork's removal code returns
what the Lean rule returns (register 12), so the legacy signature-hash and
handler proofs can use the rule's definitions.
