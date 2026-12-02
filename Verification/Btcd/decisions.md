# Verification decisions

This register records choices that affect what a proof establishes. Each entry
has a stable heading. When a choice changes, append a dated successor and link
it from the original entry. [Current work and extension status](../../docs/next.md)

## D1 · Verify the per-input production spend verdict

**Adopted November 28, 2026.** The acceptance target is the pinned btcd
Linux/riscv64 constructor and execution path for a single spend, through
Taproot. The spending transaction, input index, ordered spent coins and
consensus flags are explicit inputs. This lets the block-validation caller
supply chain context without introducing a new production API. Revisit the
boundary if a reachable consensus rule needs an input the interface cannot
express. [Acceptance contract and block boundary](ScriptVM/README.md)

## D2 · Share the Bitcoin rule and verify each executable

**Adopted November 28, 2026.** Goose/Perennial establishes a source-level
contract for unchanged Go code. The binary theorem authenticates a particular
linked image, fetches instructions and proves the ABI-level result. An ISA or
compiler change requires replay against the new artifact. A checked compiler
or ISA correspondence theorem could discharge some of that work. The current
trusted ISA is the local fragment described in the architecture guide.
Changing btcd source likewise produces a new executable identity. An unchanged
symbol theorem can be reused after checking its instruction bytes and calling
premises in the new ELF; a Go source equivalence proof alone does not establish
that either compiled executable follows the source semantics.
[Finality layers](README.md) · [ISA and ABI](RiscV/architecture.md)

## D3 · Keep the pinned btcd release unchanged

**Adopted November 28, 2026.** The reference Linux/riscv64 ELF is rebuilt
from the unmodified btcd v0.26.0 module. Verification-specific tooling and
proofs live in btclean. Any future production Go changes belong on
`roasbeef/btcd` and establish a new artifact identity. Reusable Go tooling
has its own extension entry and needs a second concrete consumer.
[Build inputs and digest](RiscV/README.md) · [Extensions](../../docs/next.md#decisions-and-extensions)

*Superseded on November 29, 2026 by [D9](#d9--modify-btcd-in-the-roasbeefbtcd-fork).*

## D4 · Account for the executing Go runtime paths

**Recorded November 28, 2026.** A write-barrier flag of zero and adequate
stack are valid hypotheses for individual proof leaves. The full production
theorem must discharge each reachable branch or compose a checked contract.
The GC buffer test uses an unsigned comparison and includes exact fits.
A successful non-flushing call preserves a separately allocated script and
returns a reusable buffer cursor and limit when the recorded writes are
disjoint from those regions. Keep allocation, scheduling and flush progress
assumptions explicit wherever they affect finite return. Revisit a runtime contract if a new path changes the
caller-visible state or its termination argument. [Tokenizer runtime](ScriptVM/README.md) · [Reservation](../../BtcLean/Impl/Btcd/RiscV/WriteBarrier.lean)

*Refined on November 29, 2026 by [D11](#d11--treat-go-runtime-paths-as-named-contracts).*


## D5 · Keep the current handoff separate from the evidence log

**Adopted November 28, 2026.** `docs/next.md` is the checked-in starting point
for resuming the work. Update an area’s revision, proof status and exit check
when its evidence changes. The wiki owns the technical contracts and the
dated notebook owns experiment results. Add a row for a new extension with
the evidence it would require and record a scope change here before changing
the full-spend acceptance target. The local `.notes/` handoff points to the
same checkpoint. [Current handoff](../../docs/next.md) · [Experiment log](log.md)

## D6 · Write the RISC-V replay tools in Go

The artifact reader, pinned build, Lean mutation checks and four Unicorn runners share a single Go module. The rebuild and mutation commands use the standard library. The emulators link to host Unicorn 2.1.4 through cgo. Each fixture keeps its setup, expected machine state and discriminating mutations beside its executable checks so a reader can follow the experiment from source to output. The separate Goose source translator keeps its pinned Perennial replay. [Go module](RiscV/) · [Worked one-byte fixture](RiscV/onebyte/main.go)

## D7 · Write the independent rule before extending machine proofs

**Adopted November 29, 2026.** `ScriptCheck` was a function type with no
interpreter behind it, so every machine theorem so far refines a rule that
does not yet exist. The work was an executable spend rule written from
the BIPs and Bitcoin Core's behaviour, independent of btcd. It is complete
as a specification: script numbers, the hashes, secp256k1 with BIP340 and
ECDSA verification, the legacy, BIP143 and BIP341 signature hashes, the
interpreter core and the spend modes have landed, and the complete rule
agrees with Bitcoin Core v28.0 data (750 of 750 runnable `script_tests.json`
rows, 120 of 120 `tx_valid.json`, 70 of 70 script-decided `tx_invalid.json`
and 4,136 of 4,136 checks over `script_assets_test.json`). The spend-modes merge is in, and the full build, the axiom audit, the module audit and `lake test` pass on Lean 4.34.1. Evidence
gaps are tracked in [issue #8](https://github.com/Roasbeef/btclean/issues/8). Consequence: new binary proof packets wait for the rule, and the
existing machine proofs stay as they are. Revisit if the rule cannot be
finished at a size a second implementation can be checked against.
[Verification ladder](../../wiki/verification-ladder.md) · [Independent verdict](ScriptVM/README.md#building-the-independent-verdict)

## D8 · Move the primary btcd claim to Go source level

**Adopted November 29, 2026.** The primary btcd claim is now that a fork's
`NewEngine` and `Execute` return the same verdict as the Lean `ScriptCheck`,
proved over the Go source with Goose and Perennial. Binary proofs become the
later rungs of the [ladder](../../wiki/verification-ladder.md). This trusts
the Go compiler, the Go runtime, Goose and Perennial's Go semantics, and it
is a claim about a fork. In exchange it survives Go upgrades, covers every
architecture with one proof and avoids proving the runtime. The weakness is
plain: closing the gap to the btcd release means upstreaming the changes or
proving the fork equivalent to the release. The source-level link of
[D2](#d2--share-the-bitcoin-rule-and-verify-each-executable) is unchanged; this
entry changes which level carries the headline claim. Revisit if the fork
moves away from the release faster than it can be upstreamed, or if a binary
framework makes the source level unnecessary.
[Go source proof](README.md)

## D9 · Modify btcd in the roasbeef/btcd fork

**Adopted November 29, 2026.** Successor to
[D3](#d3--keep-the-pinned-btcd-release-unchanged), which kept the pinned
release unchanged. btcd may now be modified on the `script-verify` branch of
`roasbeef/btcd`, first based on v0.26.0 (`280d4d2`), now on upstream btcd
master at `2c467023` (November 23, 2026; see the last update below). A spike
on this date found that
Goose translates all of `txscript/v2` v2.0.0 (347 function bodies) but rejects
`secp256k1/v4` and `secp256k1/v4/ecdsa`, and that Perennial at the pinned
revision has no model for 13 of the 28 imported packages. Ten refactors close
that gap; each carries an equivalence test and keeps the replay of Core's
`script_tests.json` green. All ten are done and pushed, with two conformance
fixes ([D14](#d14--align-the-fork-with-the-bips-where-the-library-differs)):
twelve commits ending at `ebe90b4`, and Goose still translates the package
with zero errors. Update, November 30: the fork is now seventeen commits
ending at `b2f0ec5`; the later five follow BIP341, Bitcoin Core's lax DER
parser and Core's `FindAndDelete`, and change the Go slice bounds to `int`. Update, November 30: the snapshot is now of `47c2e87`, eighteen commits; the added commit makes the fork's `NewEngine` build the sighash cache when none is supplied. Update, November 30: the snapshot is now of `9c0c0db`, twenty commits; the added two build the canonical push and the P2PKH template of the spend path directly and recognise witness programs byte by byte, so the `standard.go` and `taproot.go` declarations the spend path calls are translated with their bodies. Update, November 30: the snapshot is now of `730d3af`, twenty-one commits; the added commit writes `LockTimeThreshold` as the integer `500000000`, tests the null outpoint's hash with `bytes.Equal` and converts `Depth()` to `int` in `getStack`, so the constant, the hash test and `getStack` are proved from the translation. D3 stays in the register as the record of the Update, December 1: the snapshot is now of `713a2a4`, twenty-two commits; the added commit makes the signature paths return the new script error `ErrMissingPrevOut` where they would read a previous output, or a sighash midstate built from the previous outputs, that the engine could not resolve, and leaves every returning execution unchanged. Update, December 1: the branch is rebased onto upstream btcd master at `2c467023` (November 23, 2026); its twenty-three commits keep their messages and order, the last being `9c971df` (`24e83b1` before the rebase), and the snapshot is now of `9c971df`. Earlier commit hashes in this register are those of the branch on v0.26.0.
earlier choice. Consequence: results about the fork are not results about the
release until the changes are upstreamed or the equivalence is proved. Revisit
if a refactor cannot be kept behaviour-preserving. [Fork route](ScriptVM/README.md#the-fork-route)

## D10 · Treat cryptography as a trusted boundary for now

**Adopted November 29, 2026.** The fork calls a small set of byte-slice
functions: ECDSA verify in its DER variants, BIP340 verify, the taproot tweak
check, SHA-256, SHA-1, RIPEMD-160, HASH160, HASH256 and the tagged hash. The Go
proof assumes each returns what its Lean specification says. This keeps the
engine proof from descending into field arithmetic. Discharging the
assumption is [issue #5](https://github.com/Roasbeef/btclean/issues/5).
The boundary is now concrete: ten function bodies (eight since the snapshot
at `b2f0ec5`, where the signature parser is translated and proved) of the translated
spend path are absent because they call btcec, secp256k1 or ripemd160, and a
proof takes a contract for each as a hypothesis. Where writing the contracts
for the Schnorr and Taproot functions showed the library and the BIPs to
differ, the fork follows the BIPs (D14). The Lean curve specification itself
still owes the group law, closure of addition and scalar multiplication on the
curve, and primality of the field
and group orders. Revisit when a verified implementation of any of these
functions is available to link against, or when a bug in one is found.
[Crypto specification](../../BtcLean/Crypto/README.md)

## D11 · Treat Go runtime paths as named contracts

**Adopted November 29, 2026.** Refines [D4](#d4--account-for-the-executing-go-runtime-paths).
The first binary route reached the write barrier, the GC buffer flush and map
insertion because, at the instruction level, there is no boundary between
btcd code and the runtime. Runtime entry points are now named contracts on
the source-level and later binary rungs, not proof targets. The checked
runtime leaves stay valid as evidence about the pinned ELF. Consequence: a
binary claim states its runtime contracts, or uses an allocation-free kernel
([issue #2](https://github.com/Roasbeef/btclean/issues/2),
[issue #1](https://github.com/Roasbeef/btclean/issues/1)). Revisit a
contract if a runtime path changes caller-visible state or its termination
argument. [Why the first route reached the runtime](../../wiki/verification-ladder.md#why-the-first-route-reached-the-go-runtime)

## D12 · Move to Perennial's Lean toolchain

**Adopted November 29, 2026.** The repository was on Lean 4.30.0-rc2 and
Perennial's pin is 4.34.1. Moving to one toolchain lets a single
kernel check both the Script rule and the Go proof, instead of two kernels
agreeing on a shared contract file. The repository now uses Lean 4.34.1 with
mathlib v4.34.1, whose batteries and Qq revisions equal Perennial's. Both
builds now use Lean 4.34.1. The replay still elaborates the contract in a
second build, but the Go proofs no longer depend on it: Perennial is a Lake
dependency of this repository
([D15](#d15--build-the-go-proofs-as-a-non-default-library-on-perennial)), the
non-default `GoProof` library builds the Go proofs against the repository's
own mathlib, and `EndToEnd.lean` composes the Go triple with the consensus equality in one
kernel. [Single-kernel build](README.md#one-kernel-for-the-rule-and-the-go-proof)
The full `lake lint` runs out of memory on the shared machine and passes
module by module ([issue #9](https://github.com/Roasbeef/btclean/issues/9)).
Revisit if mathlib cannot follow the move at an acceptable cost.
[Current two-kernel replay](README.md#replay)

## D13 · Keep the instruction level as the end claim, RISC-V first

**Adopted November 29, 2026.** The goal remains a theorem about executed
instructions. RISC-V comes first because it has an official machine-readable
model and is the instruction set proof-of-execution systems run. Bitcoin Core
binaries are proved directly against the same Lean rule; ARM64 and then x86-64
follow, each as a separate proof. A reusable binary framework
([issue #7](https://github.com/Roasbeef/btclean/issues/7)) replaces
hand-stepped traces. Revisit the order if a target architecture's model is
available sooner. [Verification ladder](../../wiki/verification-ladder.md)

## D14 · Align the fork with the BIPs where the library differs

**Adopted November 29, 2026.** Writing exact accept and reject contracts for
the cryptographic boundary, and testing the wrappers against an independent
reading of BIP340 and BIP341, checks the library functions against those
specifications. Where a library function and the specification differ, the
fork follows the specification, so the theorem that the fork equals the Lean
rule can be stated without exceptions instead of carrying a model of the
library's behaviour. Two commits do this: `ef77b52`, range check on Schnorr
`s` at the boundary, per BIP340; and `ebe90b4`, TapTweak range check at the
boundary, per BIP341. Behaviour is aligned with the specification; see the
fork commits. The exported Taproot helpers off the engine path are tracked in
[issue #9](https://github.com/Roasbeef/btclean/issues/9). Consequence:
these commits are part of what must be upstreamed or proved equivalent before
a result about the fork is a result about the release. Revisit if upstream
adopts the same checks.
[What writing the contracts is for](../../wiki/verification-ladder.md#what-writing-the-contracts-is-for) · [Notebook](log.md#2026-11-29--the-complete-rule-the-fork-corpus-and-one-kernel)

## D15 · Build the Go proofs as a non-default library on Perennial

**Adopted November 29, 2026.** Perennial (`4b18a8f`) is a direct Lake
dependency, and the Go proofs are a separate library, `GoProof`, whose source
directory is `Verification/Btcd/`; every module under
`Verification/Btcd/Txscript/` is included automatically. It is not a default
target, so `lake build` builds no Perennial module. Perennial has no build
cache, and a fresh checkout pays about ten minutes once to build it from
source. In exchange one kernel checks the rule and the Go proof, as
`wpIsFinalizedTransaction_isLockTimeSatisfied` in `EndToEnd.lean` does, with
the standard three axioms and Perennial's Go-semantics assumptions as explicit
typeclass parameters. This completes the move in
[D12](#d12--move-to-perennials-lean-toolchain). Revisit if Perennial gains a
build cache, which would let the library join the default build.
[Single-kernel build](README.md#one-kernel-for-the-rule-and-the-go-proof)

## D16 · Snapshot the spend path once

**Adopted November 29, 2026.** One checked-in Goose snapshot of the whole
spend path, `TxscriptGoose/`, is generated at a recorded commit of the fork by
`generate_txscript.py`. Parallel proofs read it and never regenerate it, so
they cannot disagree about the translation or conflict on generated files. No
module may import both the finality snapshot `BtcdGoose.lean` and the
txscript snapshot, because both declare `chainhash.v2.Hash.ty`. The finality
theorem and the Script triples therefore live in separate modules with
separate audits (`GoAudit.lean` and `ScriptAudit.lean`). Consequence: a change
to the fork's spend path means regenerating the snapshot in its own change,
then rebasing proofs on it. Revisit if a proof needs both packages, which
would call for one merged snapshot.
[Snapshot layout](README.md#one-kernel-for-the-rule-and-the-go-proof)

## D17 · Check the top stack element before the witness program in the fork

**Adopted December 1, 2026.** BIP 141, Bitcoin Core's `VerifyScript` and the
Lean rule check, after the script that leaves a witness program, that the
stack is non-empty and its top element true, and only then verify the
program. The fork's `Step` now makes the same check with
`CheckErrorCondition(false)`, the check it already makes after the
scriptPubKey of a P2SH spend (fork commit `9c971df`; `24e83b1` before the fork was rebased), in place of the
top-level theorem assuming the condition of the recorded program.
Consequence: `newEngine_execute_any`, its `scriptCheck` corollary and the
`Exec.Minimal` statements lose the hypotheses `hprog` and `hcommit`, and the
commit joins those that must be upstreamed or proved equivalent before a
result about the fork is a result about the release, as in
[D14](#d14--align-the-fork-with-the-bips-where-the-library-differs). Revisit
if upstream adopts the same order.
[Finding 30](findings.md#30--the-top-stack-element-is-checked-before-the-witness-program-per-bip-141)

## D18 · Base the fork on upstream btcd master

**Adopted December 1, 2026.** The `script-verify` branch is rebased from
v0.26.0 onto upstream btcd master at `2c467023` (November 23, 2026); the
twenty-three fork commits keep their messages and order, ending at `9c971df`.
The snapshot is regenerated there. Upstream's changes on the spend path are
in the signature opcodes and `verifyWitnessProgram`: `opcodeCheckSig` tests
CONST_SCRIPTCODE first and passes a signature that does not parse to the
NULLFAIL test, the tapscript key rules move into
`checkTapscriptPubKeyEncoding` and apply to empty signatures too,
`OP_CHECKMULTISIG` checks the key's encoding for an empty signature, the
OP_SUCCESSx scan runs only in a leaf of the base version `0xc0`, and the
script error `ErrInvalidSigHashSingleIndex` takes the code before
`ErrMissingPrevOut` (now `82`). The Go-order models follow the new order, and
the proofs show that with the policy bits clear each new check passes and
each verdict is the one before; a leaf of another version succeeds without
the scan, as in the rule's `verifyTaproot`. Consequence: the top-level
statements keep their hypotheses; results are about the fork on that base,
not about a btcd release. Revisit when the fork is rebased again.

## D19 · Verify the node's call site through a sequential per-input function

**Adopted December 1, 2026.** The node calls `txscript.NewEngine` in one
place: the script validator's goroutine in `blockchain/scriptval.go`. The
goroutines, channels and quit signal are not part of the claim. One fork
commit, `8971798` on `9c971df`, moves the per-item body into the sequential
`validateInput`, and the goroutine calls it. `validateInput` is translated
into its own snapshot (`BlockchainGoose/`) on top of `TxscriptGoose`,
recorded only there, so the shared txscript snapshot and its fork hash stay
unchanged ([D16](#d16--snapshot-the-spend-path-once)). The view's Go map is
keyed by `wire.OutPoint`, and Perennial gives no semantics to `==` on array
values. The proofs therefore assume `OutPointKeyContract` rather than change
the view's key type in the fork. The error descriptions call
`btcutil.Tx.Hash` and `fmt.Sprintf`. Two builders that return a `RuleError`
hold that formatting, and `ErrorBuilders` assumes only that they return.
Consequence: the per-input verdict of the node is proved equal to
`scriptCheck` on the view's coins, and the caller facts of the engine theorem
become facts about the work item and the view. Revisit when the item loops
(`checkBlockScripts`, `ValidateTransactionScripts`) are given sequential
forms, or when Perennial models array equality.

*Update, December 1, 2026:* the fork's root `go.mod` replaces `txscript/v2`
by the in-tree `./txscript` (`7243401`), so the node packages build against
the engine the snapshot translates. Two further `blockchain` commits give the
item loop a function of its own (`txValidateItems`, shared by both
validators) with a sequential per-transaction check, and compute
`checkConnectBlock`'s flag word as a function of its six activation tests.
The goroutine validator stays outside the claim; the sequential check runs
`validateInput` on the same items.

## D20 · State termination as partial correctness, with a loop inventory

**Adopted December 1, 2026.** The Go triples are Iris weakest-precondition
statements: the postcondition holds if the call returns, and nothing is
claimed about calls that do not return. Perennial at `4b18a8f` gives no
total-correctness logic for Go: Iris-Lean has a generic total weakest
precondition (`Iris/ProgramLogic/TotalWeakestPre.lean`, with its adequacy),
but Perennial instantiates only the ordinary one for GooseLang, its `wp_*`
tactics and every specification it proves are stated with it, and its time
receipts (`GooseLang/Receipts.lean`) bound the counted steps of the
executions its adequacy theorem considers (to rule out counter overflow),
not the steps a call takes. Proving termination of `Execute` would need a
total WP for GooseLang with lifting lemmas for every Go instruction the
spend path uses, total forms of the loop rules (`for` with a variant), and
total specifications for every callee, including the trusted leaves. The
allocation semantics also has an angelic choice that loops
(`AngelicExit`), which a total statement has to exclude. None of this
exists at the pin, so the termination claim is not attempted at the Go
level.

At the model level the rule is total by construction: every function of
`BtcLean/Script` passes Lean's termination checker. `Engine/Loop/RunSteps.lean`
states the step bound of the script loop: `run` and `runWith` call `step`
at most once per remaining byte (`runFuel_eq`, `runWithFuel_eq`), so a
script of `k` bytes runs within `k` steps (`runFuel_script`); a token read
consumes at least one byte (`Token.read_progress`). `verifyScript` runs at
most four scripts (scriptSig, scriptPubKey, the redeem script, the witness
script or tapscript).

Termination inventory of the Go spend path. Every `for` loop reachable from
`NewEngine` and `Execute` in the fork at `82c9fa45` (`txscript/`, the
`scriptcrypto` package, and the `wire/v2`, standard-library and
`x/crypto/ripemd160` code the snapshot translates), with a variant read off
the source. The triples prove each loop's invariant; the variants are not
proved.

| Loop | Function | Variant |
| --- | --- | --- |
| `for !done` (`engine.go`) | `execute` | the pair (scripts left, bytes left in the current script), ordered lexicographically: each `Step` that returns `false` either advances the tokenizer by at least one byte or moves `scriptIdx` forward; `len(vm.scripts)` grows at most twice (the P2SH redeem script, the witness script), so at most four scripts run |
| `for tokenizer.Next()` | `checkScriptParses`, `IsPushOnlyScript`, `removeOpcodeRaw`, `finalOpcodeData`, `ScriptHasOpSuccess` | bytes left: `Next` parses one opcode and its data, at least one byte, or stops |
| `for _, scr := range scripts` (`engine.go`) | `NewEngine` | slice length minus index; at most three scripts |
| `for _, witElement := range vm.GetStack()` | `verifyWitnessProgram` | slice length minus index |
| `range` over `stk`/`data` | `getStack`, `setStack` | slice length minus index |
| `for i := 0; i < numPubKeys; i++`, `for i := 0; i < numSignatures; i++` | `opcodeCheckMultiSig` | count minus index; `numPubKeys ≤ 20`, `numSignatures ≤ numPubKeys` |
| `for _, sigInfo := range signatures` | `opcodeCheckMultiSig` (signature removal, NULLFAIL scan) | slice length minus index |
| `for numSignatures > 0` | `opcodeCheckMultiSig` | `numPubKeys`: every iteration decrements it, and the loop exits once `numSignatures > numPubKeys` |
| `for ; n > 0; n--`, `for i := n; i > 0; i--` | `stack.DropN`, `DupN`, `RotN`, `SwapN`, `OverN` | `n`, an `int32`: 1 to 3 from the opcode handlers, the alternate stack's depth from `Step` and the stack's depth from `setStack` (`DropN` returns at once for `n < 1`) |
| `for n > 0 { n >>= 8 }` | `scriptNum.Bytes` | the magnitude `n` (non-negative after the sign step), halved bytewise |
| `range v` | `MakeScriptNum`, `asBool` | slice length minus index |
| `for {` with an inner `for n-pc >= m && …` | `findAndDelete` | outer: script length minus `pc`, since `scriptOpEnd` returns a larger offset or a negative value that breaks; inner: `n - pc`, which grows by `m ≥ 1` per iteration (the function returns early for `m = 0`) |
| `for nodeOffset := 0; nodeOffset < numNodes; nodeOffset++` | `tapscriptRootHash` | `numNodes - nodeOffset`; the control block's size check bounds `numNodes` by `ControlBlockMaxNodeCount` (128) |
| `range` over inputs and outputs | `shallowCopyTx`, `calcSignatureHash`, `calcHashPrevOuts`, `calcHashSequence`, `calcHashOutputs`, `calcHashInputAmounts`, `calcHashInputScripts`, `fetchPrevOuts`, `prevOutsResolved`, `newTxSigHashes`, `MsgTx.btcEncode` | slice length minus index |
| `for i := 0; i < idx; i++` | `calcSignatureHash` (`SIGHASH_SINGLE`) | `idx - i` |
| `range sigHashOpts` | `calcTaprootSignatureHashRaw` | slice length minus index |
| `for len(s) > 0 && s[0] == 0`, `for i := 0; i < 32; i++` | `isHighS` | `len(s)`; `32 - i` |
| `for lenbyte > 0 …`, `for rlen > 0 …`, `for slen > 0 …`, `for i := 0; i < rlen; i++` | `scriptcrypto.parseDERLax` | the counter (`lenbyte`, `rlen`, `slen`) or `rlen - i`, each bounded by the input length |
| fixed-count loops | `ScalarInRange`, `ScalarBelowOrder`, `normalizeS` | `32 - i` (or `i` counting down) |
| block loops | `crypto/sha1` `blockGeneric`, `x/crypto/ripemd160` `block` and `Write` | bytes left, at least 64 consumed per iteration; 80 rounds per block |
| `for {` over the `Unwrap` chain | `errors.As` (Go's `as`) | the error chain; the errors the spend path passes (`txscript.Error`, `errors.errorString`) have no `Unwrap`, so the first iteration returns |

Recursion: no function on the script path calls itself, directly or
through others; `errors.As` recurses only into `Unwrap() []error` trees,
which the spend path's errors do not have. Not covered by the inventory:
the trusted leaves (btcec, secp256k1, `crypto/sha256`), whose termination
is part of what their contracts would need to state, and the free list's
non-blocking `select`s, which do not loop.

Consequence: the top-level statements are partial-correctness statements,
and the README says so. Revisit when Perennial provides a total WP for
GooseLang or a step-indexed termination argument for loops.
