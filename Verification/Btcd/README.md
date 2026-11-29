# Proving btcd transaction finality

For btcd v0.26.0, the translated `blockchain.IsFinalizedTransaction` returns
the same Boolean as `TxBody.isLockTimeSatisfied` on a represented transaction
and context, whenever the call returns. Its input loop can take at most one
backedge per slice entry. The Go proof follows the release helper and its
`MsgTx()` accessor. The Go standard library proof follows `Time.Unix()` to the
seconds stored in the receiver. [Original helper](https://github.com/btcsuite/btcd/blob/280d4d2db6400136f284f121189d9c2942425a78/blockchain/validate.go#L150-L183) · [Proof in Perennial](Proof.lean) · [Equality to the Bitcoin rule](../../BtcVerified/Impl/Btcd/Refinement.lean)

## Replay

From the root of btc-verified, with Git, Python 3, Go and elan available,
prepare a clean checkout of Perennial. Its Goose translator and Go standard
library translation are pinned together. Go needs access to its toolchain
and module cache. Lake needs the dependencies for both projects.

```sh
git clone https://github.com/mit-pdos/perennial.git ../perennial-finality
git -C ../perennial-finality checkout --detach 4b18a8f4bb14e57a2eec31007f881afa45711f2e
lake exe cache get
Verification/Btcd/check.sh ../perennial-finality
```

The script builds Goose with Go 1.26.11, verifies the pinned btcd module
and its dependencies, and regenerates the selected declarations into a temporary
directory. It compares them to the snapshot, including the struct definitions,
field descriptors and the two function bodies. In the same run, it translates
the original Go standard library and compares the `time.Time` representation
and all five clock function bodies to the Perennial module used by the proof.
Goose loads Linux/amd64 code
with cgo disabled and the `goose,purego` build tags. The root module is
v0.26.0. Its go.mod selects the v2.0.0 wire, btcutil, chainhash and txscript
modules. [Generator](generate.py) · [Generated declarations](BtcdGoose.lean) · [Release go.mod](https://github.com/btcsuite/btcd/blob/280d4d2db6400136f284f121189d9c2942425a78/go.mod)

Two Lean environments check the same contract source, both on Lean 4.34.1.
btc-verified’s checks equality to the consensus predicate. Perennial’s checks
the translated program against the contract. The replay compiles the same
`Finality.lean` file in both environments. This remains a source-level link:
each build elaborates the file separately, against its own dependencies, and
the link assumes both elaborate it to the same definitions. Each environment
audits the axioms of its headline theorems. The normal root build checks
the consensus side. Run the replay script for the Go side. [Shared contract](../../BtcVerified/Impl/Btcd/Finality.lean) · [Root audit](../../Tests/AxiomAudit.lean) · [Perennial audit](Audit.lean)

## What the proofs cover

| Obligation | Checked result |
| --- | --- |
| Lock time | Zero succeeds immediately. Below 500,000,000 the helper widens the signed height. At or above it the helper uses signed Unix seconds. Equality with either cutoff falls through to the input scan. |
| Time | The value method and pointer wrapper read the same seconds. With a monotonic reading, Go extracts the wall seconds from the packed field. Otherwise it reads the extended seconds. Epoch adjustment uses 64-bit arithmetic. The public constructor `time.Unix(s, 0)` round-trips every signed seconds word, including negative values. [Clock proofs](Unix.lean) · [Go implementation](https://github.com/golang/go/blob/go1.26.11/src/time/time.go#L181-L189) · [Perennial seconds proof](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Proof/time/Time__sec.lean) |
| Inputs | The invariant says each earlier sequence equals `0xffffffff`. The first other sequence returns false. Reaching the end returns true, including on an empty slice. Ownership of the wrapper field, message fields, slice and sequence fields is returned on every exit. |
| Loop termination | Goose’s range starts at zero, guards on signed `i < len` and increments by one. The WP uses the non-overflow lemma at the actual loop increment. The natural measure `(len.toInt - i.toInt).toNat` strictly decreases on every backedge. There is no fuel parameter or fixed test length. [Range semantics](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Golang/Defn/Slice.lean#L49-L60) |
| Bitcoin domain | The Go proof covers signed heights and times as words. The consensus theorem requires their signed values to equal the natural-valued height and chosen clock in the Lean context. The caller supplies the mapping from input pointers to the transaction’s sequence list in order. |

## Where the claim ends

The WP requires ownership of fields in valid, stable Go objects. It assumes
Perennial’s Go instruction semantics, the generated mapping from named Go
types to struct layouts, dispatch of the accessor to its generated body,
and the time package semantics. The public time constructor also requires
an initialized time package. Axiom auditing detects hidden proof admissions.
The semantic hypotheses above remain explicit parameters of the theorem.
Goose itself and its translation of Go into GooseLang are trusted.
[Go theorem](Proof.lean) · [Pinned Perennial](https://github.com/mit-pdos/perennial/tree/4b18a8f4bb14e57a2eec31007f881afa45711f2e)

Perennial’s ordinary weakest precondition establishes safety and the
postcondition upon return. The decreasing counter rules out an infinite
sequence of input-loop iterations. Whole-call termination for every modeled
execution is a stronger statement. In particular, the semantics permits a
struct-allocation choice that enters the self-looping `AngelicExit`.
[Allocation and exit semantics](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Golang/Defn/PostLang.lean#L498-L512) · [Exit step](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/Perennial/Golang/Defn/PostLang.lean#L429)

The caller still has to establish the heap relation and select the right
cutoff under BIP113. The compiled helper now has a separate
finite-return proof for the pinned Linux/riscv64 ELF. Its ABI and memory
preconditions are explicit. The published Linux/amd64 executable remains
the next architecture target. [RISC-V proof and replay](RiscV/README.md) · [Consensus roadmap](../../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Verification log](log.md)

## What another Go project can reuse

Start with a second ordinary Go function that iterates over a slice or uses
a standard-library time. Reuse the Unix lemmas and signed range measure,
then write the new function’s input ownership and return predicate. A shared
Go proof repository would own those reusable lemmas, a pinned Goose replay
and axiom checks. btc-verified would continue to own the Bitcoin rule and
its representation relation. A second consumer tells us which interfaces
deserve a package of their own. Perennial’s distributed and crash logics
are available for callers that actually need them.
