# BtcLean/Script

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
under the consensus flags (`evalWith` adds the policy flags; see below),
and it takes signature checking as a parameter: a `SignatureChecker` answers the ECDSA, Schnorr, lock-time and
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
- `Interpreter.matchSignatures_eq_ok_true_iff`: when no signature encoding
  check aborts it, the `OP_CHECKMULTISIG` walk succeeds exactly when the
  signatures verify, one for one and in order, under some subsequence of
  the keys; `Interpreter.matchSignatures_isOk`: it then never fails.
- `ConditionStack.ofList_cons`, `ConditionStack.popBack_ofList_cons`,
  `ConditionStack.toggleTop_ofList_cons`, `ConditionStack.allTrue_ofList`
  and `ConditionStack.isEmpty_ofList`: Core's compact `ConditionStack` (size
  and first false position) encodes the interpreter's list of open branches
  exactly, operation by operation.
- `Interpreter.step_pos`, `Interpreter.run_pos`,
  `evalState_opcodePosition_le` and `toNat_ofNat_opcodePosition`: each step
  advances the opcode position by one and consumes at least one byte, so
  the position never exceeds the script length and its 32-bit form does
  not wrap for a script shorter than `2 ^ 32` bytes.

Of the 1,207 tests in Bitcoin Core's `script_tests.json`, 767 need only this
layer: no witness, no P2SH, no signature opcode and no policy flag. All 767
agree on both the verdict and Core's error name. The remaining entries wait
on the spend modes and a real signature checker; all 1,207 run through the
spend rule below.

Why it matters: this is the function a spend verdict is built from, and the
one the btcd engine proof will be stated against.
[Interpreter](Interpreter/) · [Vectors and harness](../../Tests/ScriptInterpreter/) · [Bitcoin Core v28.0 `EvalScript`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L406)

## Spend modes and the `ScriptCheck` value

`scriptCheck flags` is the per-input spend verdict: given the coins a
transaction spends, an input index and the transaction, it decides whether
that input satisfies the script of the output it spends. It instantiates the
`ScriptCheck` parameter the transaction rules take. `verifyScript` is Bitcoin
Core's `VerifyScript` under the consensus flags (`verifyScriptWith` and
`scriptCheckWith` add the policy flags; see below): the legacy rule, P2SH,
native and P2SH-wrapped SegWit v0, Taproot key and script paths with the
Tapscript success scan, and the upgrade paths for unknown witness versions
and leaf versions. `SpendContext.signatureChecker` connects the interpreter
to the three signature hashes, ECDSA and Schnorr verification, and the
lock-time and sequence checks.

Checked claims:

- `verifyScript_none` and `verifyScript_none_witness`: with every flag off,
  the verdict is the plain scriptSig-then-scriptPubKey rule and ignores the
  witness.
- `verifyScript_v0_wrongLength`: under the witness flag, a version 0 program
  that is neither 20 nor 32 bytes never verifies.
- `verifyWitnessProgram_upgradable` and `verifyScript_upgradable`: an unknown
  witness version succeeds for every witness, under Core's exact conditions,
  including that the program itself must be a true stack item.
- `verifyWitnessProgram_keyPath_eq_ok_iff`: a Taproot key-path spend succeeds
  exactly when the signature's hash type is valid and `Schnorr.verify`
  accepts the output key on the BIP341 digest.
- `verifyWitnessProgram_opSuccess`: a Tapscript leaf containing a success
  opcode succeeds for every witness that passes the commitment check.
- `scriptCheck_of_length_ne`: a coin list whose length differs from the
  input count is rejected.
- `findAndDelete_eq_sighash_findAndDelete` and
  `isValidSignatureEncoding_eq_der`: the interpreter's copies of pattern
  deletion and the BIP66 check equal the signature-hash and DER definitions
  on every input.

Agreement with Bitcoin Core v28.0 test data, every flag modelled (see the
next section for the flag-by-flag account): all 1,207 rows of
`script_tests.json` on both verdict and error name, all 120 rows of
`tx_valid.json` with Core's check that their flags are maximal, all 84
script-decided rows of `tx_invalid.json` with Core's check that their flags
are minimal (190 neighbouring flag sets in all), and 4,136 of 4,136 checks
over all 2,244 entries of `script_assets_test.json`, which cover Taproot
script paths, annexes and Tapscript signatures. The 9 `BADTX` rows of
`tx_invalid.json` fail `CheckTransaction`, a non-script rule, and are out of
scope. The asset checks run each entry at the two extreme flag combinations
of Core's rule; `verifyScript_mono` makes those decide the rule over all 64
consensus flag combinations, since every entry's own flags have WITNESS
imply P2SH (checked). The build keeps a 22-entry asset sample; the full
asset run takes about an hour and a half and is started by hand, as the test
file describes; its last run predates the policy layer, which leaves the
consensus rule it checks unchanged (`verifyScriptWith_none`).

Why it matters: this is the independent rule. A proof about an
implementation's script engine is a proof that it returns this verdict.
[Spend modes](Spend/) · [Vectors and full run](../../Tests/ScriptSpend/) · [Bitcoin Core v28.0 `VerifyScript`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.cpp#L1967)

## Every script verification flag

Bitcoin Core v28.0 defines 21 script verification flags. Seven are soft
forks and so consensus (`P2SH`, `DERSIG`, `NULLDUMMY`,
`CHECKLOCKTIMEVERIFY`, `CHECKSEQUENCEVERIFY`, `WITNESS`, `TAPROOT`); fourteen
are relay policy. `VerifyFlag` names each with Core's bit and test-data
name, `VerifyFlags` is the whole flag word (`ofWord`/`toWord` decode and
encode Core's bits), and `PolicyFlags` holds the policy flags.
`evalWith`, `verifyScriptWith` and `scriptCheckWith` take the policy flags
as well as the consensus flags; the consensus definitions are unchanged.

Each policy flag, its Core error, and the `interpreter.cpp` lines it
follows (all v28.0):

| Flag | Rule | Core lines |
| --- | --- | --- |
| `STRICTENC` | DER signature with a defined hash type (`SIG_DER`, `SIG_HASHTYPE`); key 33 bytes `02`/`03` or 65 bytes `04` (`PUBKEYTYPE`) | 188-226 |
| `LOW_S` | DER signature with `S ≤ n/2` (`SIG_DER`, `SIG_HIGH_S`) | 172-186, 200-215 |
| `SIGPUSHONLY` | any scriptSig is push-only (`SIG_PUSHONLY`) | 1968-1970 |
| `MINIMALDATA` | executed pushes minimal (`MINIMALDATA`); numeric operands minimal (`UNKNOWN_ERROR`) | 431, 477-480, `CScriptNum` reads |
| `DISCOURAGE_UPGRADABLE_NOPS` | executed `OP_NOP1`, `OP_NOP4..10` fail | 594-600 |
| `CLEANSTACK` | exactly one final stack element after the P2SH step (`CLEANSTACK`) | 2056-2064 |
| `DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM` | unknown witness program fails, pay-to-anchor excepted | 1946-1953 |
| `MINIMALIF` | witness v0 `OP_IF` argument empty or `0x01` (`MINIMALIF`) | 620-626 |
| `NULLFAIL` | failed check needs empty signature(s) (`NULLFAIL`) | 340-341, 1182-1190 |
| `WITNESS_PUBKEYTYPE` | witness v0 keys compressed (`WITNESS_PUBKEYTYPE`) | 222-224 |
| `CONST_SCRIPTCODE` | legacy `OP_CODESEPARATOR` fails, even unexecuted (`OP_CODESEPARATOR`); a signature push found in the script code fails (`SIG_FINDANDDELETE`) | 326-330, 473-475, 1141-1148 |
| `DISCOURAGE_UPGRADABLE_TAPROOT_VERSION` | unknown leaf version fails | 1941-1943 |
| `DISCOURAGE_OP_SUCCESS` | `OP_SUCCESSx` fails | 1802-1806 |
| `DISCOURAGE_UPGRADABLE_PUBKEYTYPE` | tapscript key neither empty nor 32 bytes fails | 372-381 |

Checked claims:

- `evalWith_none`, `verifyScriptWith_none` and `scriptCheckWith_none`: with
  every policy flag off, each policy-aware definition is the consensus one,
  on every input.
- `evalWith_mono`: a script that succeeds under a flag set succeeds, with
  the same final stack, under every smaller flag set (the policy flags and
  the four consensus flags the interpreter reads).
- `verifyScriptWith_mono` and `scriptCheckWith_mono`: a spend that verifies
  under a flag set verifies under every smaller one with the same consensus
  flags or satisfying Core's flag assertions (WITNESS needs P2SH, CLEANSTACK
  needs P2SH and WITNESS). Without the assertion it is false, which is why
  Core asserts it.
- `verifyScriptWith_of_insert`: turning one policy flag on can only turn an
  accept into a reject; `verifyScript_of_verifyScriptWith`: whatever passes
  under policy passes under consensus.
- `verifyScript_mono` and `scriptCheck_mono`: the consensus rule is monotone
  in the consensus flags wherever WITNESS implies P2SH.
- `VerifyFlags.ofWord_toWord` and `VerifyFlags.toWord_ofWord`: the flag word
  decoder and encoder are inverse on Core's 21 bits.
- `checkMinimalPush_pushEncoding`: the push `CScript() << data` emits is
  minimal for data that is not a small number.

Every flag also has hand-written cases that fail with Core's error under
the flag and pass without it.

Why it matters: relay policy is where nodes diverge first. An exact policy
rule lets the Go-side theorems, which today assume the policy bits clear or
prove accept-only statements, be strengthened to exact statements under any
flag word.
[Flags](Interpreter/VerifyFlags.lean) · [Interpreter rules](Interpreter/PolicyStep.lean) · [Spend rules](Spend/PolicyVerifyScript.lean) · [Proofs](Spend/SoftFork.lean) · [Vectors](../../Tests/ScriptSpend.lean) · [Cases](../../Tests/ScriptPolicy.lean) · [Bitcoin Core v28.0 flags](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/interpreter.h#L45-L149)

What remains (issue #8): `eval_congr_checker` needs agreement on every
query rather than those asked; `toNat_ofNat_opcodePosition` bounds the
opcode position by the script length (so it cannot wrap for any script
shorter than `2 ^ 32` bytes) but no theorem yet ties the Taproot input index
to the transaction size limit.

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
