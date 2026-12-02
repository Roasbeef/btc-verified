# Bitcoin Script VM binary verification

[Code tour](../../../docs/code-tour.md) · [Wiki index](../../../wiki/) · [ISA models](../../../wiki/isa-models.md) · [Current handoff](../../../docs/next.md) · [Decision register](../decisions.md) · [Lab notebook](../log.md)

**Active goal.** Prove that a btcd fork's `NewEngine` and `Execute` return the
same verdict as an independent Lean `ScriptCheck`, then prove the same rule
about compiled binaries, starting with Linux/riscv64. The rule comes first: it
is complete as a specification and agrees with Bitcoin Core v28.0 data, the
proofs about the fork's Go source have started, and the machine proofs below
refine the same rule. The
earlier target, the full input-spend verdict of the unchanged v0.26.0 ELF, is
now a later rung; its checked leaves remain. The Go proofs now cover the stack
methods, the tokenizer, the lax DER parser and the ECDSA path, the hash-cache
helpers and the BIP143 sighash, Taproot verification, 64 of the 69 opcode
handlers and the five signature handlers in each script mode, `NewEngine`,
`verifyWitnessProgram`, the dispatch and execution loop, and the top-level
theorem `newEngine_execute_any` under stated assumptions (proved statements;
the assumptions are listed in the
[proof guide](../README.md#the-go-source-statement)). [Verification ladder](../../../wiki/verification-ladder.md) · [Decisions D7 to D13](../decisions.md#d7--write-the-independent-rule-before-extending-machine-proofs) · [Binary baseline](../RiscV/README.md)

The [two-track issue](https://github.com/Roasbeef/btclean/issues/4) (closed; superseded by the ladder) joins
an independent executable `ScriptCheck` with the proofs about btcd. A
[Loom pilot](https://github.com/Roasbeef/btclean/issues/3) will test
parallel proof packets against the same acceptance gate. The
[static-allocation experiment](https://github.com/Roasbeef/btclean/issues/2)
has a separate artifact and source-equivalence obligation.

## What the VM sees

The existing Lean interface is `ScriptCheck := List Coin → Nat → Tx → Bool`.
Instantiate a check for the **consensus flags active at the candidate block**.
Supply the spending transaction with its witnesses, the input index and
the spent coins in input order. Taproot signature hashing can commit to
all inputs’ amounts and scripts. A missing prevout is a caller-level failure.
In btcd’s production path the validator obtains the referenced output, passes
its script and amount and the prevout fetcher to `NewEngine`, then calls
`Execute` only if construction succeeds. Cached sighashes and signature-cache
hits must represent their mathematical values. [Existing interface](../../../BtcLean/Consensus/ScriptCheck.lean) · [btcd caller](https://github.com/btcsuite/btcd/blob/280d4d2db6400136f284f121189d9c2942425a78/blockchain/scriptval.go) · [BIP341](https://bips.dev/341/) · [BIP342](https://bips.dev/342/)

A useful outer specification is
`connectBlock(serializedBlock, parentUTXOs, chainContext) → reject | accept(updatedUTXOs)`.
It applies to a candidate extension of a specified parent. Decode according to
the chosen framing, validate the header and block commitments, derive the
active rules from history, then process transactions in order. A later
transaction can spend an output created earlier in the same block. The
semantic state update becomes visible on acceptance. Rejection yields no
committed change. The context must supply enough authenticated history for
rules such as work, median time and activation, plus any time input required
by the claimed validation boundary. Deriving that context, connecting a block
and selecting the best chain each need their own statements. No new public Go
entry point is required to prove the existing Script calls.
[Checked transaction transition](../../../BtcLean/Consensus/ApplyChecked.lean)

## Milestones and acceptance

| Milestone | Evidence required |
| --- | --- |
| Bind the machine path | Rebuild the ELF, identify real symbols and reachable code/static tables, and verify the live call boundary for construction, dispatch and execution. |
| Tokenization and execution | Specify push encodings and truncation, stack/alt-stack, conditionals, opcode semantics, numeric and Boolean encodings, budgets and per-version completion. Prove finite machine refinements for the live paths. |
| Spend modes | Compose legacy, P2SH, native and nested SegWit v0, Taproot key-path and Tapscript, including unknown-version/upgrade behavior and historical consensus flags. Track policy-only flags separately. |
| Signatures and hashes | Bind the actual sighash preimages and byte-level cryptographic calls to checked contracts, including ECDSA, Schnorr, key tweaks and Taproot commitments. Cover cache assumptions and error returns. |
| Production verdict | Prove that constructor rejection or the subsequent execution result equals the independent Lean spend rule for every represented input in scope, with finite return and caller-visible frame. Instantiate `ScriptCheck` at the transaction boundary. |

Completion requires a documented clean artifact replay, the headline theorem
in the axiom audit, `lake build`, `lake test`, `lake lint` and
`lake exe module-audit`. Include a consensus-changing negative control.
Opcode coverage counts and passing vectors are supporting evidence. The
completion gate is the production spend theorem. The x86-64 release and a
full block-state transition are separate targets. [Lab notebook](../log.md)

## Building the independent verdict

`ScriptCheck.lean` defines the per-input function type and two widening
adapters. The specification leaves, all on branch `ccr-5951c268-m40tlj`, make
one executable `scriptCheck (flags : Flags) : ScriptCheck` from them. Every
layer has landed. The spend-modes merge is in, and the full build, the axiom audit, the module audit and `lake test` pass on Lean 4.34.1.

| Layer | Required result | Status |
| --- | --- | --- |
| Values and operations | Script Boolean and signed-magnitude number decoding, minimal encoding, stack and alt-stack operations, conditional execution, opcode limits, disabled and reserved opcodes, and version-specific errors. | Landed. [Boolean](../../../BtcLean/Script/Bool.lean) · [Num](../../../BtcLean/Script/Num.lean) · [Interpreter operations](../../../BtcLean/Script/Interpreter/) |
| Evaluation | Consume raw script bytes one token at a time. On successful token reads, use `Token.read_progress` to prove termination. Preserve the distinction between a malformed token, a false final stack, and early Tapscript success. | Landed. A total `eval` follows Core's `EvalScript` with policy flags off, parametric in a `SignatureChecker`; the 767 `script_tests.json` rows that need only this layer agree on verdict and error name. [Token reader](../../../BtcLean/Script/Token.lean) · [Interpreter](../../../BtcLean/Script/Interpreter/) |
| Spend modes | Compose scriptSig, scriptPubKey and redeem/witness programs under the active consensus flags. Include legacy, P2SH, SegWit v0 and Taproot's key, script and upgrade paths. | Landed. `verifyScript`, `verifyWitnessProgram`, `SpendContext.signatureChecker` and `scriptCheck`. [Spend](../../../BtcLean/Script/Spend/) |
| Cryptography | The exact sighash bytes and signature checks used at each spend mode, then the byte-level primitives and cache entries connected to those mathematical results. | Landed. SHA-1, RIPEMD-160, HASH160, secp256k1 with key parsing and BIP340 (all 19 official vectors); ECDSA with strict and lax DER (66 Wycheproof rows; consensus accepts both `s` and `n - s`, proved); legacy and BIP143 sighashes (all 500 rows of `sighash.json`); the BIP341 signature message with the BIP342 extension and the Taproot script-path commitment (every BIP341 wallet vector). [Crypto](../../../BtcLean/Crypto/README.md) · [Sighash](../../../BtcLean/Script/Sighash/) · [Taproot](../../../BtcLean/Script/Taproot/) |
| Boundary | Instantiate `ScriptCheck` with the active rules, transaction, input index and ordered spent coins. Prove the verdict of the fork, and later of the binaries, refines it. | The Lean instantiation is landed. The refinement of the fork is proved under stated assumptions (`newEngine_execute_any_scriptCheck`; see the [proof guide](../README.md#the-go-source-statement) and the [engine guide](../Txscript/Engine/README.md#what-is-left)); the binaries are not started. |

Agreement of the complete rule with Bitcoin Core v28.0 data: 1,207 of 1,207
rows of `script_tests.json` (verdict and error name, the 457 policy-flag rows
included), 120 of 120 rows of `tx_valid.json`, 84 of 84 script-decided rows of
`tx_invalid.json`, and
4,252 of 4,252 checks over all 2,244 entries of `script_assets_test.json`
(Taproot script paths, annexes and Tapscript signatures). The build keeps a
22-entry asset sample; the full asset run is manual and takes about an hour and
a half. What remains before the complete Core v28.0 script rule can be claimed
is [issue #20](https://github.com/Roasbeef/btclean/issues/20); the open curve
obligations are [issue #5](https://github.com/Roasbeef/btclean/issues/5).
[Vectors and harness](../../../Tests/ScriptSpend/) · [Full run](../../../Tests/ScriptSpend/FullRun.lean)

This specification must remain independent of btcd's opcode table and linked
control flow. Bitcoin Core comparisons provide finite cross-checks; they do
not define or prove the Lean rule. [Current interface](../../../BtcLean/Consensus/ScriptCheck.lean) · [Token reader](../../../BtcLean/Script/Token.lean) · [Success scan](../../../BtcLean/Script/OpSuccess.lean)

The first value leaf now defines Script's Boolean interpretation. It proves
that arbitrary runs of zero bytes, including a final negative-zero sign byte,
are false, and that these are the only false encodings. Golden
vectors distinguish `00 80` from `80 00`. Numeric decoding, conditional
execution and the final stack verdict remain open. [Boolean rule](../../../BtcLean/Script/Bool.lean) · [Vectors](../../../Tests/GoldenVectors.lean)

### The fork route

The primary btcd claim is now over Go source, for the `script-verify` branch of
`roasbeef/btcd`, first based on v0.26.0 (`280d4d2`) and since December 1,
2026 on upstream btcd master at `2c467023` (November 23, 2026). A Goose spike on November 29, 2026 at Perennial pin `4b18a8f`
translated all of `txscript/v2` v2.0.0 with zero errors: 347 function bodies and
about 31.8K lines of output. It rejected `secp256k1/v4` (two overlapping struct
copies `*f = *val` and one function-literal initialiser) and
`secp256k1/v4/ecdsa` (a package-variable initialiser). Perennial at that pin has
no model for 13 of the 28 imported packages and no total-correctness logic.
[Notebook entry](../log.md#2026-11-29--goose-spike-and-the-strategy-change)

Ten refactors prepare the engine, and two specification alignments follow
them. All twelve commits are pushed, ending at `ebe90b4`. Every step kept
txscript's tests green, and Goose still translates the package with zero
errors. The branch has moved on since: it is now based on upstream btcd
master at `2c467023` (November 23, 2026), and the snapshot the proofs use is
the fork at `9c971df`. The commit hashes in this section, including the
table, are those of the branch on v0.26.0, before the rebase; the rebased
commits keep their messages and order, and `24e83b1` is now `9c971df`. The
later commits named in the [findings register](../findings.md) are `c15308e` (`int` instead of `int32`
slice bounds, which Goose translates), `fa77fb7` and `a94a61e` (BIP341's
infinity check on the tweaked key, and the exported Taproot helpers following
BIP341), `06a0fee` (signature parsing follows Bitcoin Core's lax DER parser,
`parseDERLax`, with low-S normalisation as in Core) and `b2f0ec5`
(signature removal follows Core's `FindAndDelete`), then `47c2e87`
(the fork's `NewEngine` builds the sighash cache when none is supplied), then
`a7338a8` (the spend path builds the canonical push of a nested witness program
and the P2PKH template directly), `9c0c0db` (witness programs are recognised
byte by byte) and `730d3af` (the integer lock-time threshold, `bytes.Equal` on
the outpoint hash and an `int` length in `getStack`), then `713a2a4` (where a
signature path reads a previous output or sighash midstate that the engine could
not resolve, it returns the script error `ErrMissingPrevOut`), then `24e83b1`
(after the script that leaves a witness program, `Step` checks the top stack
element with `CheckErrorCondition(false)` before verifying the program, in the
order of BIP 141). The verdict corpus test
and the 300,000-case comparisons with a second rendering of Core's code are
the fork's own checks, recorded there; they were not rerun for this page.

| Step | Change | Commit |
| --- | --- | --- |
| 1 | `halfOrder` as a 32-byte constant | `4280bd2` |
| 2 | Remove trace logging from the engine | `7b28b5b` |
| 3 | OP_SUCCESS set as a static `[256]bool` | `f1ee5a7` |
| 4 | Switch dispatch instead of the opcode function field | `42b28e3` |
| 5 | Signature verifiers as tagged structs instead of an interface | `496a2aa` |
| 6 | Crypto routed through `internal/scriptcrypto`, a narrow byte-slice boundary | `80fb320` |
| 7 | Prevouts resolved once into a slice instead of the fetcher interface | `66feeb9` |
| 8 | Signature cache confined to one wrapper | `e1f3aee` |
| 9 | Error descriptions without `fmt` | `d177732` |
| 10 | Preallocated stacks | `204a597` |
| Alignment | Range check on Schnorr `s` at the boundary, per BIP340 | `ef77b52` |
| Alignment | TapTweak range check at the boundary, per BIP341 | `ebe90b4` |

A verdict corpus test records the exact verdict of all 6,735 spends in Core's
`script_tests.json`, `tx_valid.json` and `tx_invalid.json` and in the Taproot
reference tests, against a golden file generated from untouched v0.26.0. Every
commit matches it.

The two alignments come from writing exact accept and reject contracts for the
crypto boundary and testing the wrappers against an independent reading of
BIP340 and BIP341. Where the library and the specification differ, the fork
follows the specification at the boundary: it checks the BIP340 range of `s`
itself, and the Taproot output-key computation applies BIP341's range check
on the TapTweak. The theorem can then be stated without exceptions. Behaviour is
aligned with the specification; see the fork commits. [Decision D14](../decisions.md#d14--align-the-fork-with-the-bips-where-the-library-differs) · [Notebook](../log.md#2026-11-29--the-complete-rule-the-fork-corpus-and-one-kernel)

The cryptographic boundary is a set of byte-slice functions that the Go proof
assumes return what the Lean specification says. Exactly eight function bodies
of the translated spend path are absent because they call btcec, secp256k1 or
ripemd160: `Ripemd160`, `ECDSAPubKeyParses`, `ECDSAVerifyRS`,
`SchnorrPubKeyParse`, `SchnorrSignatureParse`, `SchnorrVerify`,
`TaprootOutputKey` and `taprootOutputKeyFromTweak`. The ECDSA signature
parser has a body and is proved equal to `Der.parseLax`
([cryptographic boundary](../Txscript/Crypto/README.md)). Discharging the
eight is [issue #5](https://github.com/Roasbeef/btclean/issues/5); the
exported Taproot helpers off the engine path are tracked in
[issue #9](https://github.com/Roasbeef/btclean/issues/9). The machine
proofs elsewhere in this document are about the unchanged v0.26.0 ELF and do
not describe the fork. [Fork decision](../decisions.md#d9--modify-btcd-in-the-roasbeefbtcd-fork) · [Go proof setup and snapshot](../README.md#one-kernel-for-the-rule-and-the-go-proof) · [Verification ladder](../../../wiki/verification-ladder.md)

The engine proofs against the rule: 64 of 69 opcode handlers have
`HandlerRefines` theorems; the five signature opcodes have Go-order models
proved equal to the rule and Go-level refinement theorems in each script mode;
`NewEngine`, `verifyWitnessProgram`, the dispatch and execution loop and
`newEngine_execute_any` are proved under stated assumptions. The list of what
remains is in the [engine guide](../Txscript/Engine/README.md#what-is-left).

### Reducing the linked runtime surface

The present binary proof follows the unchanged btcd executable. Its tokenizer
uses pointer publication and its OP_SUCCESS set uses a Go map. Those choices
make write barriers, stack switching, hashing and map insertion reachable in
the machine proof. A separate btcd-fork experiment could keep the same Script
verdict while using fixed buffers and a static success lookup. It would need
an equivalence theorem against the old behavior and a newly pinned executable;
the current artifact theorem would still describe the original binary.
[Static-kernel experiment](https://github.com/Roasbeef/btclean/issues/2)

Handwritten Schnorr or ECDSA assembly could give cryptographic routines a
smaller memory and call boundary, but it would not remove Go runtime paths in
the surrounding engine and would need separate RISC-V and x86-64 proofs.
TinyGo has configurable memory managers, including one that rejects all
allocations, and a different compiler/runtime pipeline. Its standard-library
compatibility table does not establish that btcd builds or runs unchanged.
A bounded verifier kernel is the useful first TinyGo experiment; it would be
a second target, not evidence for the pinned btcd binary. [TinyGo feasibility issue](https://github.com/Roasbeef/btclean/issues/1) · [TinyGo options](https://tinygo.org/docs/reference/usage/important-options/) · [Package matrix](https://tinygo.org/docs/reference/lang-support/stdlib/) · [Compiler pipeline](https://tinygo.org/docs/concepts/compiler-internals/pipeline/)

## First checked handler

The first machine theorem starts at `txscript/v2.opcodeCodeSeparator` after
dispatch. For every represented tokenizer position it returns a nil Go error
in x10 and x11. It writes the byte offset following the separator to the
engine. With a non-nil Taproot context it also writes the current opcode's
zero-based ordinal to that context. Lean specifies the entire resulting
memory as these ordered field stores, the return PC, and the preserved
registers. Interpreting the stores as separate fields uses ordinary disjoint
Go objects. The machine assumes successful ordinary RAM accesses. The
caller still owes the connection from script bytes and branch execution to
the supplied positions, and from the saved fields to the signature hash.
[Independent rule](../../../BtcLean/Script/CodeSeparator.lean) · [Machine theorem](../../../BtcLean/Impl/Btcd/RiscV/CodeSeparator.lean) · [BIP342 signature message](https://bips.dev/342/#common-signature-message-extension)

In the byte sequence `02 aa bb ab`, the three bytes `02 aa bb` form one
push. The separator `ab` has ordinal 1, and the next byte offset is 4.
In the emulator check, changing the load at instruction offset 16 substitutes
4 for 1 in the Taproot field. That experiment tests the handler's state
change. The end-to-end spend-verdict negative control remains open.

| ELF observation | Value |
| --- | --- |
| Entry and size | `0x2cafe0`, 32 bytes, nine instructions |
| SHA-256 of symbol | `aee711dfcaf15e9d4d49f8e6e357d4a453619c47eb8a9c6698c84f4d3304232e` |
| Engine offsets in ELF debug information | `lastCodeSep` 160, `tokenizer` 168, `taprootCtx` 416 |
| Tokenizer offsets | `offset` 28 and `opcodePos` 32, giving engine offsets 196 and 200 |
| Taproot context offset | `codeSepPos` 24 |

From the repository root, replay the binary proofs and axiom audit. The separator driver independently executes the extracted handler under Unicorn, checks the memory writes and preserved registers, and exercises the altered instruction. The emulator commands below use the shared native library setup. [Unicorn setup](../RiscV/README.md#native-unicorn-setup)

```sh
go -C Verification/Btcd/RiscV run ./replay
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./separator "$elf"
```

To inspect the field offsets independently, run the following against the
same ELF and read the corresponding `DW_AT_data_member_location` entries.

```sh
llvm-dwarfdump --show-children \
  -n github.com/btcsuite/btcd/txscript/v2.Engine \
  -n github.com/btcsuite/btcd/txscript/v2.ScriptTokenizer \
  -n github.com/btcsuite/btcd/txscript/v2.taprootExecutionCtx \
  "$PWD/.lake/btcd-riscv64/btcd"
```

## Independent Bitcoin Core comparison

At Core commit `cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b`, `EvalScript`
advances a byte iterator with `GetOp` and increments an ordinal once per
opcode, including opcodes in an inactive branch. An executed separator saves
the advanced iterator and the ordinal. The Taproot signature message
serializes the ordinal. Core stores this ordinal in its execution data even
in modes where the signature message ignores it. The btcd handler branches
on the presence of a Taproot context. [Core execution loop](https://github.com/bitcoin/bitcoin/blob/cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b/src/script/interpreter.cpp#L443-L457) · [Separator case](https://github.com/bitcoin/bitcoin/blob/cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b/src/script/interpreter.cpp#L1058-L1066) · [Taproot signature message](https://github.com/bitcoin/bitcoin/blob/cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b/src/script/interpreter.cpp#L1570-L1576)

The four-case native check calls Core's Tapscript interpreter directly. It
observes an ordinal of 0 for an initial separator, 1 after a two-byte data
push, 0xffffffff when the only separator is skipped, and 4 for the separator
after that skipped branch. These cases exercise parsing and conditional
execution in Core. The programs contain no signature opcode and the harness
does not call the full spend verifier. [Harness](core_separator.cpp)

Run from the btclean root. Set `core_src` to the pinned Core checkout
and `core_build` to its static kernel build. The following paths match the
local comparison checkout on this host.

```sh
core_src=/Users/roasbeef/codez/bitcoin-btcd-oracle
core_build="$core_src/build-btcd-consensus-oracle"
test "$(git -C "$core_src" rev-parse HEAD)" = cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b &&
  c++ -std=c++20 -I"$core_src/src" -I"$core_build/src" \
    Verification/Btcd/ScriptVM/core_separator.cpp \
    "$core_build/lib/libbitcoinkernel.a" "$core_build/lib/libbitcoin_crypto.a" \
    "$core_build/src/secp256k1/lib/libsecp256k1.a" -o .lake/btcd-riscv64/core-separator &&
  .lake/btcd-riscv64/core-separator
```

## From raw bytes to the tokenizer

Lean now parses one opcode at a time. `Token.read_consumes` gives the exact
byte partition and payload on success. `Token.read_progress` gives a finite
measure for a loop that repeatedly reads tokens. Ten checked examples include
truncated length fields, a high-bit PUSHDATA4 length, non-minimal pushes and
a separator byte inside a push. Lexical parsing leaves policy, stack-element
limits and OP_SUCCESSx handling to the interpreter. The latter can finish
without parsing a later malformed push. [Lean reader](../../../BtcLean/Script/Token.lean) · [Golden vectors](../../../Tests/GoldenVectors.lean) · [Core parser](https://github.com/bitcoin/bitcoin/blob/cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b/src/script/script.cpp#L313-L365)

The ELF replay verifies the static Go opcode table at `0xaf49a0`
(SHA-256 `d4022dfa79a5d8ba317490763b832584f1c14d0dca01338d62107793950f6297`).
All 256 records have the expected opcode and length. For opcode `0xab`,
the function-value pointer at record offset 32 names descriptor `0x661738`,
whose first word is the proved entry `0x2cafe0`. The ELF supplies the
table's initial contents. A machine proof still has to establish that Go
initialization sets `opcodeArrayRef` to this table and that dispatch reads
the represented entry. [Replay implementation](../RiscV/internal/artifact/)

### Linked tokenizer entry

The replay authenticates all 1,408 bytes of `(*ScriptTokenizer).Next` at
`0x2d5ca0` (symbol SHA-256
`9f313228062c85d4baabb0f05955e4c47c0d5f1f554becd4a712274297d4b62c`).
The checked entry paths assume the Go stack guard at `g+16` is below
`sp-40` in the unsigned comparison, so no stack growth is needed. The
168-byte frame's return-address slot must be disjoint from code and the
88-byte tokenizer. The stopping proof requires a halfword-aligned return PC.
The RV64 model assumes the ordinary memory accesses succeed.
[Entry, frame and ordinal theorems](../../../BtcLean/Impl/Btcd/RiscV/Tokenizer.lean)

| Entry condition | Checked machine outcome |
| --- | --- |
| Error interface already set | The call returns false without inspecting the cursor. |
| Error interface nil, signed cursor at or past signed length | The call returns false. For a represented list length and natural cursor this is exactly an empty remaining suffix. |
| Error interface nil, signed cursor below signed length | The call reaches the opcode block at `+68` and increments `opcodePos` before lookup at `+78`. The first increment takes the initial 32-bit all-ones word to zero. |

On both stopping paths the last instruction is a real RET. The return PC,
stack pointer, return-address register, false result and preserved registers
are specified. Memory equals one eight-byte return-address spill. The machine
executes two stores of the same word at that address. On the live path the
memory equality also includes the four-byte ordinal store. The byte cursor
has yet to advance. Even an attempt that later sees a malformed push has
already counted its opcode.

The emulator covers an empty script, exact EOF, a cursor past the end, a
sticky error with bytes left, and two live attempts. Altering the strict
cursor comparison to accept equality makes it count another opcode at EOF.
The negative Lean replay updates the decode annotation before requiring the
classification proof to fail. Run from the repository root after the ordinary
ELF replay.

```sh
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./negative "$elf"
go -C Verification/Btcd/RiscV run ./tokenizer "$elf"
```

### Linked opcode lookup

`Tokenizer.entry_selects_width` follows a live call from the actual entry
through the branch at `Next+132`. The PC-relative load at `+82` reads the
pointer at `0xaf75a0`. The code bounds-checks the cursor, loads one unsigned
script byte, multiplies it by 40 and loads the eight-byte length at record
offset 24. Lean checks each of the 256 extracted words against the token
framing. The parser and table proof share the direct-push length and length-prefix
classifications. For width one, Lean also proves that the actual reader consumes
only the opcode and leaves any following bytes untouched. Opcode zero and bytes
`0x4f…0xff` have width one and reach `+136`. Direct pushes of 1–75 bytes and
PUSHDATA1/2/4 reach `+206`. The latter three encode the length-prefix size as −1, −2 or −4.
The theorem specifies the register values, the saved return address and the
incremented ordinal. The byte cursor still points at the original opcode.
[Proof](../../../BtcLean/Impl/Btcd/RiscV/TokenizerLookup.lean) · [Table theorem](../../../BtcLean/Impl/Btcd/RiscV/OpcodeTable.lean)

The caller supplies a represented in-range cursor, sufficient stack, the
initialized package pointer, and the mapped table length words. The frame
spill and ordinal store must leave the code, script, pointer and length
words readable. The proof derives preservation of the tokenizer header from
its field offsets. Go package initialization and concurrent runtime activity
remain caller obligations. The emulator installs the initialized pointer and
executes the pinned instruction and data bytes. For each opcode, it starts
at byte offset three after a two-byte push. Changing the stride to 32 sends
`OP_CODESEPARATOR` to `+206`. The Lean mutation replay changes the
instruction annotation too, then requires failure at the width load. Both
checks use the commands above. A separate control changes the Lean parser’s
direct-push cutoff from 75 to 74. The parser compiles and the unchanged ELF table
fails its agreement proof at opcode 75.

The direct-push path has a narrower machine result. For `02 aa bb` at cursor
zero, the selected width reaches `Next+238` with its two frame stores and
payload-bound registers. A composed suffix writes cursor three at `Next+244`.
A further theorem reads the linked barrier flag and reaches `Next+272` when
disabled, or the linked trampoline at `0x282080` when enabled. It specifies
the old opcode pointer and return PC. The disabled branch then stores the
opcode record and two-byte payload length and capacity before reaching
`Next+304`. Separate local theorems write the payload pointer, then return
true through the linked epilogue. A combined theorem starts at the represented
width branch and reaches RET with exact final memory, PC and stack. A further
theorem derives its post-store flag, width and saved-return reads from entry
values and separation. A separate theorem
checks the literal `Token.read` result; relating final heap readbacks to that
token remains open. [Direct-push prefix](../../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectPush.lean) · [Barrier choice](../../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectBarrierChoice.lean) · [Entry readbacks](../../../BtcLean/Impl/Btcd/RiscV/TokenizerDirectReadbacks.lean)

### One-byte returns and Go's write barrier

For opcode zero and bytes `0x4f…0xff`, btcd advances its signed 32-bit cursor
by one, stores the selected record at tokenizer offset 40, clears all three
data-slice words and returns true. The represented ordinal already advanced
during lookup. On a live entry the signed length exceeds the current cursor,
so the successor fits in int32. The independent reader returns the same opcode,
empty payload and unchanged trailing bytes. The interpreter still has to
execute or reject the opcode according to its Script version and flags.
[Disabled-barrier theorem](../../../BtcLean/Impl/Btcd/RiscV/TokenizerOneByte.lean) · [Enabled-barrier theorem](../../../BtcLean/Impl/Btcd/RiscV/TokenizerBarrier.lean)

| Runtime condition | Checked result |
| --- | --- |
| Flag word at `0xb1c310` equals zero | Finite return from the actual entry. The frame consists of the saved return address, ordinal, byte cursor, opcode pointer and nil slice. A disjoint backing array retains the same bytes for the next call. |
| Flag nonzero and 24 bytes available | The actual trampoline at `0x28b6d0`, three-pointer stub at `0x81ad8` and reservation routine at `0x7ff80` reserve the words and return. Next logs the new opcode pointer, old opcode pointer and old data pointer before publishing the token. Lean proves both RETs, the full caller-visible frame, the outgoing script view, the advanced buffer cursor and preserved buffer limit. |
| Flag nonzero and fewer than 24 bytes available | From the reservation entry, Lean follows the capacity test, 23 register spills and the ABI thunk to the entry of `runtime.wbBufFlush`. The emulator independently reaches the same PC from the tokenizer entry. [Short-buffer theorem](../../../BtcLean/Impl/Btcd/RiscV/BarrierFlush.lean#L87) |

The enabled theorem requires the caller to represent the per-P buffer after
the initial stack and tokenizer writes. The room bound rules out address wrap.
The outgoing script and buffer metadata require the stated separation between
the script backing bytes, tokenizer object, frames, metadata and log writes.
The published opcode field is the record's **address**. Dispatch must still
supply a mapping for the record's first byte and function descriptor and prove
that they survive subsequent writes. The ELF extractor checks their initial
contents for the opcode bytes and the separator descriptor. A general
disjoint-read theorem is available for carrying mapped data through this call.
[Runtime contracts](../../../BtcLean/Impl/Btcd/RiscV/WriteBarrier.lean) · [Data and code extraction](../RiscV/internal/artifact/)

A separate linked processor theorem reaches the `runtime.wbBufFlush1`
capacity branch. Its unsigned threshold is a computed word count of 512. A
caller must establish cursor validity before interpreting it as occupancy. The theorem
checks both successor PCs and the return-address spill. Another local theorem
starts at the ordinary +66 successor and resets P's buffer cursor at +78,
after two stack stores. A composed theorem reaches +78 from processor entry
under its separation and ordinary-count premises. A local theorem reads the
linked global shading byte from +78 and selects +100 when zero or +124 when
nonzero, with unchanged memory. The zero branch reaches the common scan
header at +184 after two exact stack writes. A bounded theorem skips three
zero words and reaches the scan exit at +648, preserving memory. Nonzero
pointer processing, the processor return and reservation retry remain open.
[Processor prefix](../../../BtcLean/Impl/Btcd/RiscV/FlushWorkPrefix.lean) · [Composed entry](../../../BtcLean/Impl/Btcd/RiscV/FlushWorkThroughReset.lean) · [Zero path](../../../BtcLean/Impl/Btcd/RiscV/FlushWorkZeroShade.lean) · [Three-word scan](../../../BtcLean/Impl/Btcd/RiscV/FlushWorkScanFirst.lean)

```sh
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./replay
go -C Verification/Btcd/RiscV run ./negative "$elf"
go -C Verification/Btcd/RiscV run ./onebyte "$elf"
```

The emulator starts at Next's entry with a nonempty previous data slice. All
178 one-byte opcode values return with the barrier off, with 24 available
buffer bytes, and with 32 available buffer bytes. It checks all 32 registers, every
write and the script bytes. A legal increment by two skips the following
opcode. An inclusive buffer comparison sends an exact fit to flush.
Lean rejects each corresponding semantic proof after decoding the mutation.
[Independent replay](../RiscV/onebyte/) · [Negative controls](../RiscV/negative/)

The short-buffer proof sets the return address to the reload block and follows
`runtime.wbBufFlush.abi0` at `0x82850` to `runtime.wbBufFlush` at `0x4b5e8`.
From that entry, `WriteBarrier.selects_flush_path` follows seven instructions
through the signed comparison on `g.m.dying`. A positive 32-bit value selects
the discard block at `0x4b5fe`. Zero and negative values select the
system-stack call setup at `0x4b620`. Both paths have saved the return address
16 bytes below the incoming stack pointer. The emulator checks 1, 0 and −1,
including the two writes of that same address. [Flush branch](../../../BtcLean/Impl/Btcd/RiscV/BarrierFlush.lean#L122) · [Signed emulator cases](../RiscV/onebyte/flush.go)

From that same flush entry, a positive dying value has a finite return proof. The only surviving stores are the saved return address and the reset of the buffer cursor. The cursor points back to the backing buffer start at `p + 0x2560`, and the exclusive end is preserved. A nonpositive value reaches `runtime.systemstack.abi0` at `0x80108` with the return PC at flush offset 70. Its outgoing stack slot contains `0x661530`. The read-only word there names the linked callback, `runtime.wbBufFlush.func1` at `0x78468`. The proof assumes an ordinary mapped memory representation, including that descriptor. The Go artifact reader checks the file contents, and the emulator follows the stack slot back to the descriptor in guest memory. [Discard proof](../../../BtcLean/Impl/Btcd/RiscV/FlushDiscard.lean#L87) · [System-stack call proof](../../../BtcLean/Impl/Btcd/RiscV/FlushSystemStack.lean#L49)

Go's `systemstack` takes three routes to the callback. On the signal goroutine or the scheduler goroutine (`g0`), it tail-calls the callback on the current stack. On the current user goroutine, it saves the user's return address, suspension PC and stack pointer, switches to the scheduler stack and calls the same callback. The user path requires the live cgo flag and saved context pointer to be zero and the runtime objects and spills to occupy the represented memory ranges. The ELF check establishes the loader's initial cgo byte. [Direct routes](../../../BtcLean/Impl/Btcd/RiscV/SystemStack.lean) · [User stack switch and memory](../../../BtcLean/Impl/Btcd/RiscV/SystemStackDispatch.lean)

With sufficient stack, the callback reads the Go processor pointer from `g.m.p` and passes it to `runtime.wbBufFlush1` at `0x4b638`. Two return proofs start from the continuations. Given the represented post-call frame, the callback restores its caller's stack. On the switched path, the runtime then restores the user goroutine, clears its saved stack pointer and retires RET. To compose those proofs we still have to execute the buffer processor, account for its heap writes, and show that the reservation retry makes progress. [Callback call and return](../../../BtcLean/Impl/Btcd/RiscV/FlushCallback.lean) · [User restoration](../../../BtcLean/Impl/Btcd/RiscV/SystemStackRestore.lean) · [Go flush implementation](https://github.com/golang/go/blob/go1.26.11/src/runtime/mwbbuf.go#L166-L224)

## The Tapscript success scan

After btcd checks the Taproot commitment, `ScriptHasOpSuccess` scans token boundaries. An `OP_SUCCESSx` in a skipped conditional counts. The scanner skips identical bytes inside pushed data. If the helper returns false, btcd checks the leaf version. For a base leaf it checks the script parses before executing it. This ordering explains how a base leaf containing `50 4c` succeeds while `6a 4c` fails with a malformed push. The spend fixtures recompute the commitment for each leaf and leave policy-only discouragement flags off. [BIP342](https://bips.dev/342/) · [Consensus fixtures and commands](opsuccess/)

| Boundary | Checked result |
| --- | --- |
| Independent rule | For any byte list, Lean proves exactly where scanning stops. The preceding tokens are complete and each consumes at least one byte. [Scan and prefix theorem](../../../BtcLean/Script/OpSuccess.lean) |
| Scanner and constructor | The linked scanner passes version zero and the original slice to the constructor. Given sufficient stack, the constructor returns the slice, a zero byte cursor, an initial opcode ordinal of −1, and nil error. [Scanner entry](../../../BtcLean/Impl/Btcd/RiscV/SuccessScan.lean) · [Constructor](../../../BtcLean/Impl/Btcd/RiscV/SuccessConstructor.lean) |
| Empty script | From scanner entry through its own RET, an empty slice returns false. The proof executes the constructor, the 88-byte copy, and the real `Next`. It restores the link, stack and goroutine register and preserves each read outside its frame range. [Complete theorem](../../../BtcLean/Impl/Btcd/RiscV/SuccessScanEmpty.lean) · [Copy of all tokenizer fields](../../../BtcLean/Impl/Btcd/RiscV/SuccessScanCopy.lean) |
| Current opcode | After a successful `Next`, the linked code copies one byte from the current opcode record to its stack and passes that key and the live map pointer through the trampoline to `runtime.mapaccess2`. The linked return blocks inspect the low Boolean byte, return true on a map hit, retry on a miss, and return false when `Next` stops. [Call with the key](../../../BtcLean/Impl/Btcd/RiscV/SuccessMapCall.lean) · [Return and retry](../../../BtcLean/Impl/Btcd/RiscV/SuccessScan.lean) |
| Success set | The initializer literal at `0x670cb0` has the BIP342 membership result for every byte. Each of the 87 index values passes the corresponding byte’s address to the real `runtime.mapassign`. At the assignment return PC the loop advances, and the barrier-disabled publication stores the map pointer in the package global. [Key-set equality](../../../BtcLean/Impl/Btcd/RiscV/SuccessMapKeys.lean) · [Initializer instructions](../../../BtcLean/Impl/Btcd/RiscV/SuccessMapInit.lean) |
| Insertion prefix | The linked assignment hashes the first key, selects the table, probes an empty group, chooses lane zero and reaches `internal/runtime/maps.typedmemmove` in local or partially composed theorems. The wrapper reaches `runtime.typedmemmove`, whose disabled-barrier path calls `runtime.memmove` with a one-byte size. The forward byte-copy path executed by the first guest insertion returns to `runtime.typedmemmove`, which then returns to the wrapper. A backward-order memmove theorem is separate. The wrapper and `mapassign` returns, complete assignment-entry composition and 87-key invariant remain open. [Hash return](../../../BtcLean/Impl/Btcd/RiscV/SuccessAssignHashReturn.lean) · [Composed copy call](../../../BtcLean/Impl/Btcd/RiscV/SuccessAssignFirstCopyCall.lean) · [Typed-copy return](../../../BtcLean/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean) |
| Hashing the current key | For a represented nonempty map with no write in progress, the lookup follows the type descriptor to `runtime.memhash8`. It resumes at `mapaccess2 +102` with the hash of the input byte, the map seed and the process key words. [Composed machine theorem](../../../BtcLean/Impl/Btcd/RiscV/SuccessMapHashReturn.lean) · [Hash formula](../../../BtcLean/Impl/Btcd/RiscV/SuccessByteHash.lean) |
| Selecting a group | The linked lookup handles one-entry and larger directories. It loads the table, chooses a group, and reads its eight control bytes. Subtraction can mark an extra lane when a borrow crosses a byte boundary. Every true tag match is marked. [Directory selection](../../../BtcLean/Impl/Btcd/RiscV/SuccessDirectory.lean) · [Group mask](../../../BtcLean/Impl/Btcd/RiscV/SuccessGroupMatch.lean) |
| Comparing a candidate | The lookup isolates the lowest marked bit, reads Go's trailing-zero table and calls the key type's `runtime.memequal8`. A mismatch removes that candidate before retry. When no candidates remain, a vacant lane ends lookup. Otherwise it advances the group index. For a 128-slot table the first 16 visits cover every group exactly once. [Comparison](../../../BtcLean/Impl/Btcd/RiscV/SuccessProbeKey.lean) · [Miss and retry](../../../BtcLean/Impl/Btcd/RiscV/SuccessProbeMiss.lean) · [Probe order](../../../BtcLean/Impl/Btcd/RiscV/SuccessProbeSequence.lean) |
| Returning to the caller | From the entry of `runtime.mapaccess2`, Lean follows hashing and a first group with no matching tag and a vacancy through RET. It also follows the first matching control lane to RET when its stored key equals the query. Both proofs identify the returned pointer and Boolean, restored caller registers and exact frame writes. [Entry-to-RET theorems](../../../BtcLean/Impl/Btcd/RiscV/SuccessLookupReturn.lean) · [First-group miss](../../../BtcLean/Impl/Btcd/RiscV/SuccessFirstProbe.lean) · [First-candidate hit](../../../BtcLean/Impl/Btcd/RiscV/SuccessFirstProbeHit.lean) |
| Colliding key | For a first group with one candidate and a vacancy, the lookup calls `memequal8`, rejects an unequal byte, clears that candidate and returns false. The pinned seed and process keys place `0x54` and resident `0x89` at the same tag and group. [Machine proof](../../../BtcLean/Impl/Btcd/RiscV/SuccessCollisionMiss.lean) |
| Complete scanner cases | From scanner entry through RET, a leading success byte whose first candidate stores that byte returns true. The singleton `0x54` collides with `0x89`, returns false, retries `Next` and agrees with the independent exhausted result. Both theorems carry the original frame and goroutine. [Hit](../../../BtcLean/Impl/Btcd/RiscV/SuccessScanOneHit.lean) · [Collision miss](../../../BtcLean/Impl/Btcd/RiscV/SuccessScanCollision.lean) |
| Cross-checks | The default Go command compares the Lean scan with btcd on 535 inputs. The native command compares btcd and Bitcoin Core on nine committed script-path spends, including rejection of `54 6a` and acceptance of `89 6a`. [Replay](opsuccess/) |

The first map insertion now has a further local runtime-copy proof. After the
wrapper, the linked `runtime.typedmemmove` body takes its distinct-pointer,
disabled-barrier branch, reads the one-byte key type and calls
`runtime.memmove` with the destination, source, size and exact frame. The
actual first insertion has destination below source. A new linked theorem
follows that forward one-byte memmove path through RET, with exactly one byte
store, advanced pointers and zero remaining length; the guest checks the
same path. A separate backward-order theorem covers the other address order.
The linked `runtime.typedmemmove` epilogue then restores the wrapper's return
address and stack pointer without another store. Its composed theorem carries
the copied byte through that RET. The wrapper and mapassign returns, general
placement invariant and scan composition remain open. [Runtime copy prefix](../../../BtcLean/Impl/Btcd/RiscV/SuccessRuntimeTypedCopyPrefix.lean) · [Typed-copy return](../../../BtcLean/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean) · [Guest checkpoint](../RiscV/successscan/initialize.go)

For a nonempty script, the general proof must relate each probed group to the keys placed by insertion, carry that invariant through candidate and group retries, and show that completed tokenizer calls advance the remaining script. After `mapassign` returns, the initializer loads from its returned element pointer even though the instruction discards the value. A runtime contract must therefore supply readable memory there. Frame writes must also preserve the script backing bytes and caller text. btcd narrows the slice length to signed 32 bits when testing exhaustion. A caller proving equivalence for Bitcoin spends must supply that length bound from the enclosing transaction and block. The independent Lean scan accepts arbitrary lists. [Tokenizer domain](../../../BtcLean/Impl/Btcd/RiscV/Tokenizer.lean) · [Current handoff](../../../docs/next.md)

The +604 vacancy and destination leaves are now composed into one theorem
reaching the first key-copy call. The earlier assignment prefix still has
separate premises, and the wrapper return and insertion writes remain open.
[Composed call](../../../BtcLean/Impl/Btcd/RiscV/SuccessAssignFirstCopyCall.lean)
