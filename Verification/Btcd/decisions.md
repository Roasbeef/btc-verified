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
