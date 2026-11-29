# BtcVerified/Script

The `Script` type: a Bitcoin Script program as it exists on the wire — raw,
CompactSize-length-prefixed bytes, type-distinct from anonymous byte strings
like witness items. `TxIn.scriptSig` and `TxOut.scriptPubKey` are `Script`s.

Checked claims:

- `instCodecScript`: the script codec satisfies round-trip and canonicality,
  inherited from the counted byte list.
- `Packed.instPackedCodecScript`: the packed encoder and decoder agree with
  the specification, inherited from the packed counted-list codec. Both
  instances live beside `Script` in `Script.lean`.

Keeping the program text raw is a protocol fact, not a simplification: Bitcoin
tokenizes a script only at execution time, and consensus never requires the
bytes to tokenize. Mainnet relies on this — most current coinbase scriptSigs
do not tokenize (pool tags whose bytes read as truncated pushes), and an
output script that fails to tokenize is merely unspendable, not invalid. So
the wire layer accepts every byte string, and the execution layer can request
one token at a time.

Why it matters: scripts are where transaction validity ultimately gets decided.
Giving programs their own type now — with the protocol's real
syntax/execution boundary built in — is the anchor the script-language layer
attaches to without touching the serialization stack.

## Executed code separators

`CodeSeparator.executed` records the byte immediately after the last executed
separator and, in Tapscript, its opcode ordinal.
`executed_byteAfter` and `executed_tapPosition` specify each field. These
positions can differ whenever an earlier opcode pushes data. They determine
which script suffix or opcode position later signature checks commit to.
The first btcd VM proof connects this transition to the linked RISC-V
handler. [Rule](CodeSeparator.lean) · [Machine proof and replay](../../Verification/Btcd/ScriptVM/README.md)

## Reading a token

`Token.read` accepts an opcode and the remaining raw bytes. It parses direct
pushes and PUSHDATA1/2/4 with the wire codec's little-endian reader. A missing
length or short payload fails at that opcode. The VM decides when to request
another token, including when a Tapscript OP_SUCCESSx ends processing.

- `Token.read_consumes` proves the opcode survives the read, payload and suffix
  recover the original operand bytes, and the new suffix begins at exactly the
  token's byte size.
- `Token.read_progress` proves each successful read strictly shortens the
  script suffix, including a zero-byte push.

The tokenizer supplies the byte and ordinal coordinates used by signature
checks. Ten executable vectors cover push encodings and truncation.
[Token rules](Token.lean) · [Vectors](../../Tests/GoldenVectors.lean)
