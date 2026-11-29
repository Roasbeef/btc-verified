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
ordinary scriptPubKey with a truncated push can be created even though it fails
when evaluated. So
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

## Boolean stack items

`castToBool` evaluates a stack item as bytes. An all-zero item is false; an
otherwise zero item ending in `0x80` is negative zero and is also false. A
nonzero byte before the final position is true even if the final byte is
`0x80`. This rule is independent of btcd's stack implementation.

Checked claims:

- `castToBool_zero_cons`: a leading zero byte does not change the result.
- `castToBool_zeros` and `castToBool_negative_zero`: positive and negative zero
  are false at every prefix length.
- `castToBool_nonzero_prefix`: a nonzero byte before the final position is true.
- `castToBool_false_iff`: these are the only false encodings for any byte list.

Why it matters: conditional execution, `OP_VERIFY`, and the final stack
verdict all consume Script Boolean values. The surrounding VM still needs to
enforce version-specific minimal-if and clean-stack rules.
[Lean rule](Bool.lean) · [Vectors](../../Tests/GoldenVectors.lean) · [Bitcoin Core v28.0 reference](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L46-L63)

## Script numbers

Arithmetic opcodes read a stack item as a little-endian signed-magnitude
integer: the top bit of the last byte is the sign, and the empty string is
zero. `ScriptNum.encode` produces the one minimal encoding of each integer,
and `ScriptNum.read` applies the operand length limit and, when the active
rules demand it, the minimal-encoding test.

Checked claims:

- `ScriptNum.decode_encode`: decoding the minimal encoding of an integer
  returns that integer.
- `ScriptNum.isMinimal_iff_exists_encode` and
  `ScriptNum.encode_decode_of_isMinimal`: the minimal byte strings are exactly
  the encodings, and re-encoding a minimal string returns it unchanged.
- `ScriptNum.encode_length_le` and `ScriptNum.abs_decode_lt`: an integer fits
  in `k` bytes exactly when its magnitude is below `2 ^ (8 * k - 1)`.
- `ScriptNum.castToBool_eq_decide_decode_ne_zero`: a stack item is true
  exactly when it decodes to a nonzero number, for every byte string.
- `ScriptNum.read_eq_some_iff` and `ScriptNum.read_eq_none_iff`: a read
  succeeds exactly when the length limit and the requested minimality hold.

Why it matters: every arithmetic, comparison, lock-time and multisig-count
opcode goes through this decoding, and the 4-byte operand limit with 5-byte
results is where implementations have historically diverged.
[Lean rule](Num.lean) · [Vectors](../../Tests/ScriptNum.lean)

## Legacy and SegWit v0 signature hashes

A signature commits to a digest of the spending transaction, chosen by the
hash type that follows the signature. `Sighash.legacy` is the original
algorithm, including the removal of `OP_CODESEPARATOR` from the script code
and the value `01 00…00` returned when `SIGHASH_SINGLE` has no matching
output. `Sighash.witnessV0` is the BIP143 digest, which also commits to the
spent amount. `findAndDelete` removes a pattern at token boundaries, as the
legacy signature opcodes require.

Checked claims:

- `Sighash.legacy_eq_digest`, `Sighash.legacy_single_bug` and
  `Sighash.legacy_of_length_le_index`: the legacy result is the double
  SHA-256 of the stated preimage, except in the two cases that return one.
- `Sighash.witnessV0Preimage_eq`: the BIP143 preimage is the field sequence
  the BIP lists.
- `Sighash.legacy_eq_of_inputCommitments` and
  `Sighash.witnessV0_eq_of_inputCommitments`: neither digest depends on any
  input's scriptSig or witness.
- `Sighash.legacy_anyoneCanPay_eq`, `Sighash.legacy_none_eq`,
  `Sighash.legacy_single_eq` and their `witnessV0` counterparts: each hash
  type ignores exactly the inputs or outputs it is meant to leave unsigned.
- `Sighash.findAndDelete_of_not_infix` and
  `Sighash.findAndDelete_length_le`: deleting a pattern that never occurs
  changes nothing, and deletion never lengthens a script.

All 500 rows of Bitcoin Core's `sighash.json` and every worked example in
BIP143 agree with these definitions; twelve rows and the BIP143 examples are
kept as build-time checks.

Why it matters: the digest is what a signature check verifies, so a spend
rule is only as exact as its signature hash.
[Legacy](Sighash/Legacy.lean) · [BIP143](Sighash/WitnessV0.lean) · [Vectors](../../Tests/Sighash.lean) · [BIP143 text](https://bips.dev/143/)

## Taproot signature message and script-path commitment

A Taproot output is a 32-byte key. A key-path spend signs the BIP341
signature message directly. A script-path spend reveals a script and a
control block, and the verifier recomputes the output key from the leaf
hash, the merkle path and the internal key. `Sighash.taproot` is the
signature message with the BIP342 extension for script paths, and
`Taproot.verifyScriptPath` is the commitment check.

Checked claims:

- `Sighash.Taproot.taproot_eq_some` and
  `Sighash.Taproot.taproot_eq_none_of_not_messageDefined`:
  the digest is the `TapSighash` tagged hash of the stated fields, and it is
  undefined exactly for an invalid hash type, `SIGHASH_SINGLE` without a
  matching output, a spent-output list of the wrong length, or an index
  that names no input.
- `Sighash.Taproot.taproot_anyoneCanPay_eq` and
  `Sighash.Taproot.taproot_none_eq`: the
  message ignores the other inputs under `ANYONECANPAY` and the outputs under
  `SIGHASH_NONE`.
- `Taproot.ControlBlock.parse_isSome_iff`: a control block parses exactly
  when its length is `33 + 32 m` for some `m ≤ 128`.
- `Taproot.verifyScriptPath_eq_true_iff`: the check accepts exactly when the
  tweaked internal key equals the output key with the parity the control
  block states.
- `Taproot.tapBranchHash_comm`: a branch hash does not depend on the order
  of its two children.

Every entry of the BIP341 wallet test vectors agrees: leaf hashes, merkle
roots, tweaks, output keys, all twelve control blocks, and the signature
message, digest and published signature for each of the seven signed inputs.
Those vectors contain no annex and no script-path signature, so those two
branches are covered by the theorems only.

Why it matters: Taproot spends are decided by these two computations before
any script runs.
[Signature message](Sighash/Taproot.lean) · [Commitment](Taproot/) · [Vectors](../../Tests/Taproot.lean) · [BIP341](https://bips.dev/341/)

## The interpreter

`eval` runs one script against a stack and returns the final stack or an
error, one token at a time, with termination from `Token.read_progress`
rather than a step budget. It is written from Bitcoin Core's `EvalScript`
with every policy-only flag off, and it takes signature checking as a
parameter: a `SignatureChecker` answers the ECDSA, Schnorr, lock-time and
sequence questions, so the signature hashes and curve checks plug in from
outside. Stacks are lists with the top element first.

Checked claims:

- `Interpreter.eval_nil`: the empty script returns its input stack.
- `Interpreter.eval_of_length_gt`: before Tapscript, a script longer than
  10,000 bytes fails.
- `Interpreter.eval_stackCount_le`, `Interpreter.eval_fits` and
  `Interpreter.run_fits`: from a stack of at most 1,000 elements of at most
  520 bytes, every intermediate and final stack stays within both limits.
- `Interpreter.eval_directPush` and `Interpreter.eval_dup_drop`: a direct
  push appends exactly its data, and `OP_DUP OP_DROP` leaves a nonempty stack
  unchanged.
- `Interpreter.run_skipped` and `Interpreter.run_zero_if_endIf`: an
  unexecuted branch over ordinary opcodes changes nothing, and
  `OP_0 OP_IF … OP_ENDIF` skips its body.
- `Interpreter.eval_congr_checker`: two checkers that answer every question
  alike give the same result.

Of the 1,207 tests in Bitcoin Core's `script_tests.json`, 767 need only this
layer: no witness, no P2SH, no signature opcode and no policy flag. All 767
agree on both the verdict and Core's error name. The remaining entries wait
on the spend modes and a real signature checker. The multisignature walk and
the interpreter's own `findAndDelete` are exercised by hand-written cases
only, and the list-of-Booleans condition stack is argued, not proved, equal
to Core's compact form.

Why it matters: this is the function a spend verdict is built from, and the
one the btcd engine proof will be stated against.
[Interpreter](Interpreter/) · [Vectors and harness](../../Tests/ScriptInterpreter/) · [Bitcoin Core v28.0 `EvalScript`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L406)

## Tapscript success opcodes

Once the Taproot commitment has been checked, BIP342 looks for a success
opcode at a token boundary. In the base leaf `50 4c`, opcode 80 succeeds
before the scanner reaches the truncated push. In `01 50 4c`, the first
token pushes the byte `50` as data. The scanner then reaches the truncated
push and reports a parsing error. [BIP342](https://bips.dev/342/)

- `OpSuccessScan.scan_eq_iff` characterizes each of the three outcomes for
  every byte list. A prefix of complete ordinary tokens leads to a success
  opcode, the end of the script, or a malformed token.
- `OpSuccessScan.scan_eq_found_iff` leaves every byte after the first
  success opcode unconstrained. The scan also visits tokens in branches that
  ordinary execution would skip.

The btcd helper returns a single Boolean. The caller still has to distinguish
ordinary execution, a parse failure, and the upgrade rules for other leaf
versions. [Lean rule](OpSuccess.lean) · [Machine proofs and cross-checks](../../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan)
