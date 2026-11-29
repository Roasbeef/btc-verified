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
proofs live in btc-verified. Any future production Go changes belong on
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
caller-visible state or its termination argument. [Tokenizer runtime](ScriptVM/README.md) · [Reservation](../../BtcVerified/Impl/Btcd/RiscV/WriteBarrier.lean)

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
does not yet exist. The next work is an executable spend rule written from
the BIPs and Bitcoin Core's behaviour, independent of btcd. It is in
progress: script numbers, the hashes, secp256k1 with BIP340 verification and
the legacy and BIP143 signature hashes have landed; the interpreter core,
ECDSA and the BIP341 commitment are in flight; the spend modes are not
started. Consequence: new binary proof packets wait for the rule, and the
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
diverges from the release faster than it can be upstreamed, or if a binary
framework makes the source level unnecessary.
[Go source proof](README.md)

## D9 · Modify btcd in the roasbeef/btcd fork

**Adopted November 29, 2026.** Successor to
[D3](#d3--keep-the-pinned-btcd-release-unchanged), which kept the pinned
release unchanged. btcd may now be modified on the `script-verify` branch of
`roasbeef/btcd`, based on v0.26.0 (`280d4d2`). A spike on this date found that
Goose translates all of `txscript/v2` v2.0.0 (347 function bodies) but rejects
`secp256k1/v4` and `secp256k1/v4/ecdsa`, and that Perennial at the pinned
revision has no model for 13 of the 28 imported packages. Ten refactors close
that gap; each carries an equivalence test and keeps the replay of Core's
`script_tests.json` green. D3 stays in the register as the record of the
earlier choice. Consequence: results about the fork are not results about the
release until the changes are upstreamed or the equivalence is proved. Revisit
if a refactor cannot be kept behaviour-preserving. [Fork route](ScriptVM/README.md#the-fork-route)

## D10 · Treat cryptography as a trusted boundary for now

**Adopted November 29, 2026.** The fork calls a small set of byte-slice
functions: ECDSA verify in its DER variants, BIP340 verify, the taproot tweak
check, SHA-256, SHA-1, RIPEMD-160, HASH160, HASH256 and the tagged hash. The Go
proof assumes each returns what its Lean specification says. This keeps the
engine proof from descending into field arithmetic. Discharging the
assumption is [issue #5](https://github.com/Roasbeef/btc-verified/issues/5).
The Lean curve specification itself still owes the group law, closure of
addition and scalar multiplication on the curve, and primality of the field
and group orders. Revisit when a verified implementation of any of these
functions is available to link against, or when a bug in one is found.
[Crypto specification](../../BtcVerified/Crypto/README.md)

## D11 · Treat Go runtime paths as named contracts

**Adopted November 29, 2026.** Refines [D4](#d4--account-for-the-executing-go-runtime-paths).
The first binary route reached the write barrier, the GC buffer flush and map
insertion because, at the instruction level, there is no boundary between
btcd code and the runtime. Runtime entry points are now named contracts on
the source-level and later binary rungs, not proof targets. The checked
runtime leaves stay valid as evidence about the pinned ELF. Consequence: a
binary claim states its runtime contracts, or uses an allocation-free kernel
([issue #2](https://github.com/Roasbeef/btc-verified/issues/2),
[issue #1](https://github.com/Roasbeef/btc-verified/issues/1)). Revisit a
contract if a runtime path changes caller-visible state or its termination
argument. [Why the first route reached the runtime](../../wiki/verification-ladder.md#why-the-first-route-reached-the-go-runtime)

## D12 · Move to Perennial's Lean toolchain

**Adopted November 29, 2026.** The repository was on Lean 4.30.0-rc2 and
Perennial's pin is 4.34.1. Moving to one toolchain lets a single
kernel check both the Script rule and the Go proof, instead of two kernels
agreeing on a shared contract file. The repository now uses Lean 4.34.1 with
mathlib v4.34.1, whose batteries and Qq revisions equal Perennial's. Both
builds now use Lean 4.34.1. The replay still elaborates the contract in two
separate builds until Perennial becomes a Lake dependency of this repository.
Since November 29, 2026 it is one: the non-default `GoProof` library builds
the Go proofs against the repository's own mathlib, and
`EndToEnd.lean` composes the Go triple with the consensus equality in one
kernel. [Single-kernel build](README.md#one-kernel-for-the-rule-and-the-go-proof)
Revisit if mathlib cannot follow the move at an acceptable cost.
[Current two-kernel replay](README.md#replay)

## D13 · Keep the instruction level as the end claim, RISC-V first

**Adopted November 29, 2026.** The goal remains a theorem about executed
instructions. RISC-V comes first because it has an official machine-readable
model and is the instruction set proof-of-execution systems run. Bitcoin Core
binaries are proved directly against the same Lean rule; ARM64 and then x86-64
follow, each as a separate proof. A reusable binary framework
([issue #7](https://github.com/Roasbeef/btc-verified/issues/7)) replaces
hand-stepped traces. Revisit the order if a target architecture's model is
available sooner. [Verification ladder](../../wiki/verification-ladder.md)
