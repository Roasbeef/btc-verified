# btclean

[Code tour](docs/code-tour.md) · [Wiki index](wiki/) · [Verification ladder](wiki/verification-ladder.md) · [ISA models](wiki/isa-models.md) · [Current verification handoff](docs/next.md) · [Proof decisions](Verification/Btcd/decisions.md)

[![CI](https://github.com/ProofOfKeags/btc-verified/actions/workflows/ci.yml/badge.svg?branch=master)](https://github.com/ProofOfKeags/btc-verified/actions/workflows/ci.yml?query=branch%3Amaster)

btclean proves, in Lean 4, that Bitcoin node software computes Bitcoin's
consensus rules.

**What it is.** Two things live in this repository. The first is a
specification: Bitcoin's transactions, blocks, hashes, Script and ledger rules,
written as executable Lean definitions with theorems about them. The second is
a set of proofs that real implementations return the same answer as that
specification, starting with the Script engine of
[btcd](https://github.com/btcsuite/btcd).

**Why.** Every node has to reach the same verdict on every transaction and
every block. If two implementations disagree on a single input, the network
can split. Tests only cover the inputs someone thought to write down, and the
inputs that cause trouble are the ones nobody thought of. A proof covers every
input, and Lean rechecks it on each build.

**How.** The work goes in four steps, each one closer to the code that runs.

1. **Write the rule.** The rule is written in Lean from the BIPs and from
   Bitcoin Core's behaviour, independent of any client's source. It is run
   against Core's own test vectors and against real mainnet blocks at build
   time, and an axiom audit fails the build if a headline theorem rests on an
   unproved assumption.
2. **Prove the source.** For btcd, [Goose](https://github.com/goose-lang/goose)
   translates the Go source into a form that
   [Perennial](https://github.com/mit-pdos/perennial) gives a semantics to
   inside Lean. The proofs then show that the engine's `NewEngine` and
   `Execute` return the rule's verdict. This is proved today for every kind of
   spend, under a stated list of assumptions, on a fork of btcd with small
   changes that make the code translatable.
3. **Prove the binary.** A source-level proof trusts the compiler and the
   language runtime. The end goal is a proof at the instruction set (ISA)
   level: the RISC-V machine code of the node computes the same verdict. ARM64
   and x86-64 follow as separate proofs against the same rule.
4. **Cover Bitcoin Core.** There is no program logic for C++ in Lean, and this
   project does not build one. Core's path is the binary: its RISC-V build
   proved against the same rule, possibly with LLVM IR as a shared layer for
   Clang output. Until then Core is covered two ways. Transcription proofs
   restate Core algorithms in Lean and prove them against the specification
   (the merkle root is done). Differential testing runs a pinned Core build and
   the Lean implementation through the same kernel C interface on fuzzed
   inputs and compares the results.

The repository grows as small "proof leaves". Each module builds cleanly,
states exactly what it proves, and makes the next claim easier to state.

The consensus model is its own executable object. Core's design shapes its
initial boundaries, but Core's C++ is not the definition. Models shaped like
an implementation live under `Impl/`, and the intended connection is a proved
equivalence over accepted raw block extensions and their state transitions.
That gives Bitcoin Core, its forks and other implementations one common
protocol object to compare against.

The long-term aim, laid out in the roadmap below, is machine-checked proofs of
the guarantees Bitcoin is valued for: that its rules cap issuance below 21
million coins, and that the fork-choice rule selects the valid chain backed by
the most work.

## What this fork is

`btclean` is a fork of [btc-verified](https://github.com/ProofOfKeags/btc-verified).
It keeps everything upstream proves and adds steps 2 and 3 above: connecting
the Lean rules to the code nodes run. The Lean library is named `BtcLean` here
(`BtcVerified` upstream).

The question is asked one spend at a time: given a transaction input, the
output it spends and a set of flags, does the program return the verdict the
rule gives? The answer is built as a ladder. The bottom rung is the Lean rule.
Each higher rung proves a more concrete artifact against that same rule and
trusts less.

```mermaid
flowchart TD
    bips["BIPs and Bitcoin Core test vectors"] --> rule
    rule["Rung 1: independent Lean rule<br/>scriptCheck / verifyScript"]
    rule --> go["Rung 2: Go source of a btcd fork<br/>NewEngine + Execute"]
    rule --> fw["Rung 3: RISC-V binary framework"]
    fw --> bin["Rung 4: btcd RISC-V binary"]
    fw --> core["Rung 5: Bitcoin Core RISC-V binary"]
    go -. "same verdict, more concrete artifact" .-> bin
    bin --> isa["Rung 6: ARM64, x86-64"]
    core --> isa
    classDef done fill:#d5f5d5,stroke:#2b7a2b,color:#000
    classDef part fill:#fff3c4,stroke:#a07a00,color:#000
    classDef todo fill:#eeeeee,stroke:#777777,color:#000
    class rule done
    class go part
    class fw,bin,core,isa todo
```

Green is complete, yellow is proved under stated assumptions, grey is not
started. [The verification ladder](wiki/verification-ladder.md) says what each
rung trusts.

### How the Go-source proof is built

The Go proof never leaves Lean. [Goose](https://github.com/goose-lang/goose)
translates the fork's Go source into GooseLang terms; Perennial gives those
terms a semantics and an Iris program logic in Lean; the proofs are
weakest-precondition statements about the translated functions, and the same
kernel that checks the rule checks them.

```mermaid
flowchart LR
    subgraph gosrc["Go"]
        fork["btcd fork<br/>branch script-verify"]
    end
    subgraph trans["Translation (trusted)"]
        goose["Goose"]
    end
    subgraph lean["Lean 4, one kernel"]
        snap["TxscriptGoose/<br/>251 translated bodies"]
        per["Perennial<br/>Go semantics + Iris logic"]
        proofs["Verification/Btcd/Txscript/<br/>function-by-function proofs"]
        rule2["BtcLean/Script/<br/>the independent rule"]
        top["newEngine_execute_any"]
    end
    fork --> goose --> snap
    snap --> proofs
    per --> proofs
    rule2 --> proofs
    proofs --> top
```

The fork changes btcd where the original source cannot be translated or
reasoned about (function-valued opcode tables, maps built at start-up,
logging, interface dispatch on the signature path). Each change is one commit
on [`script-verify`](https://github.com/Roasbeef/btcd/tree/script-verify),
which is based on upstream btcd master at `2c467023` (November 23, 2026), and
is recorded in [`decisions.md`](Verification/Btcd/decisions.md). The claim is
about the fork, not about a btcd release.

Inside the proof, the engine is layered the way the Go code is. Each layer is
proved against the matching piece of the rule and the layer above uses it as a
theorem.

```mermaid
flowchart BT
    leaves["Leaves: stack, script numbers, tokenizer,<br/>lax DER, opcode handlers"]
    sig["Signature paths: legacy, witness v0, tapscript<br/>CHECKSIG, CHECKSIGADD, CHECKMULTISIG, sighash"]
    tap["Taproot: leaf and branch hashes,<br/>control block, commitment, key spend"]
    step["One step: dispatch over all 256 opcodes,<br/>executeOpcode, Step"]
    setup["Setup: NewEngine, witness program detection,<br/>verifyWitnessProgram"]
    loop["Loop: Execute, script-to-script transitions,<br/>the final stack check"]
    top["newEngine_execute_any:<br/>Execute returns nil exactly when verifyScript accepts"]
    crypto["Assumed: hash and curve primitives<br/>(byte-slice contracts)"]
    leaves --> step
    sig --> step
    tap --> setup
    step --> loop
    setup --> loop
    loop --> top
    crypto -.-> sig
    crypto -.-> tap
```

### Progress

| Rung | Status |
| --- | --- |
| 1. Independent Lean rule | Complete as a specification, for every one of Core's 21 script verification flags, consensus and policy. Agrees with Bitcoin Core v28.0 data: all 1,207 rows of `script_tests.json` (verdict and error name), all of `tx_valid.json` with Core's maximal-flags check, every script-decided row of `tx_invalid.json` with its minimal-flags check, and all of `script_assets_test.json`. With the policy flags off it is the consensus rule, and every flag only adds failures; both are proved. |
| 2. Go source of the btcd fork | The top-level statement is proved under stated assumptions. For legacy, P2SH, native and nested P2WPKH and P2WSH, Taproot key and script path, and witness versions without rules: `NewEngine` returns an error and the rule fails the spend, or `Execute` returns `nil` exactly when the rule accepts it. |
| 3. RISC-V binary framework | Designed, not started. |
| 4. btcd RISC-V binary | Finality and a set of Script leaves are checked on the unchanged v0.26.0 ELF. Nothing on the fork yet. |
| 5, 6. Core binary, other ISAs | Not started. |

The rung 2 theorems are `newEngine_execute_any` and
`newEngine_execute_any_scriptCheck` in
[`Engine/Loop/ExecWitnessTop.lean`](Verification/Btcd/Txscript/Engine/Loop/ExecWitnessTop.lean).
They are checked by `lake build GoProof`, with an axiom audit that admits only
Lean's three standard axioms and the `bv_decide` certificates of the codecs.

What they assume, in short (the full list, hypothesis by hypothesis, is in
[The Go-source statement](Verification/Btcd/README.md#the-go-source-statement)):

- **Cryptography.** The hash functions and the secp256k1 operations are
  contracts on byte slices: each is assumed to return what its Lean
  specification says.
- **Some standard-library and package state.** The SHA-256 digest object,
  the `wire` free list, the
  signature cache, two legacy signature helpers stated as contracts, and
  that Go runs the package initialisers: the package state, the opcode
  table included, is what a translated, proved initialisation leaves. The
  facts with a proof from a translated body (`bytes.Buffer`,
  `bytes.Compare`, `errors.As`, the `wire` output, outpoint and CompactSize
  writers, the witness-free transaction serialiser, `binary.Write`) are not assumptions of the statement.
- **Caller facts.** The index names an input, the previous outputs resolve and
  match the spent outputs, a supplied sighash cache was built for this
  transaction, the amount is the spent amount. The accept-only form
  (`Exec.Minimal.newEngine_execute_any`: `Execute` returns `nil` only when the
  rule accepts) does not need the previous outputs to resolve, only to match
  where they do: an unresolved one makes the fork return an error.
- **Flags.** The policy-only flag bits are clear; the witness flag comes with
  the P2SH flag. The accept-only form allows every policy bit set, so it
  covers the mempool's `StandardVerifyFlags`: with any flag word `Execute`
  returns `nil` only when the consensus rule accepts.
- **Size bounds** that consensus-valid data meets.
- **The Go semantics and the translation.** Perennial's model of Go and Goose
  are trusted.

The statements are partial correctness: they say what holds when the call
returns.

### Next steps

Tracked in [issue #10](https://github.com/Roasbeef/btclean/issues/10), cheap
first:

1. Prove that the fork's callers resolve every previous output, which the
   exact statement assumes (the accept-only statement does not).
2. Discharge more of the standard-library and package-state assumptions, and
   narrow the size bounds.
3. Extend the accept-only theorems to the remaining policy flag bits
   (CONST_SCRIPTCODE and the signature-encoding bits remain), then
   to every flag word.
4. Prove the caller facts for the fork's own block and mempool validation
   paths.
5. The cryptographic leaves: prove them from source or connect them to an
   existing machine-checked implementation. SHA-1 (`crypto/sha1.Sum`) and
   RIPEMD-160 (`x/crypto/ripemd160`) are proved from Go source, and so is
   SHA-256 (`crypto/sha256.Sum256` and the digest object) from Go's generic
   implementation, given that it is the one executed; the tagged hash is
   still a contract.
6. Rungs 3 and 4: the binary framework, then the fork's RISC-V binary against
   the same rule ([issue #7](https://github.com/Roasbeef/btclean/issues/7)).

Where to read more: [`Verification/Btcd/README.md`](Verification/Btcd/README.md)
for the Go proofs, [`findings.md`](Verification/Btcd/findings.md) for what the
work turned up, [`log.md`](Verification/Btcd/log.md) for the lab notebook, and
[`docs/next.md`](docs/next.md) for the current handoff.

## Current proof leaves

What is proved so far, by directory. Each directory's README carries the
precise checked claims, theorem by theorem; each line here is the plain
statement of what stands.

- [`Serialize/`](BtcLean/Serialize/README.md): Every encoder/decoder
  pair carries machine-checked proofs that decoding inverts encoding and that
  each value has exactly one accepted encoding, including Bitcoin's
  CompactSize integers.
- [`Crypto/`](BtcLean/Crypto/README.md): Computable SHA-256, SHA-1,
  RIPEMD-160 and HASH160 checked against published test vectors, the secp256k1
  curve with public-key parsing, proved to be an elliptic-curve group over a
  proved-prime field with a generator of prime order and exactly as many
  points as that order, BIP340 Schnorr verification and ECDSA
  verification with both DER parsers checked against the official and
  Wycheproof vectors, and Bitcoin's merkle tree with proofs of
  exactly what a merkle root does and does not commit to, including the
  defense against the CVE-2012-2459 duplication attack.
- [`Transaction/`](BtcLean/Transaction/README.md): Bitcoin transactions,
  including the degenerate empty object Core decodes plus ordinary legacy and
  SegWit forms, with verified serialization in both directions and proofs that
  transaction ids are binding commitments to the transaction.
- [`Block/`](BtcLean/Block/README.md): Every byte of a block parses
  through a verified codec (checked against real mainnet blocks), block
  hashes are proved binding, the coinbase's SegWit witness commitment
  provably binds every witness in the block, and a chain's tip hash provably
  commits to the entire history behind it.
- [`Script/`](BtcLean/Script/README.md): Raw Bitcoin scripts with proofs
  of token boundaries, Boolean and signed-number stack values, executed code
  separator positions and when a Tapscript success opcode ends validation, plus
  an independent spend rule, with signature hashes, interpreter and spend
  modes, under every consensus and policy flag, that agrees with Bitcoin
  Core's script, transaction and Taproot test vectors, Core's static
  count of signature operations with its bounds and standard-template values,
  and the block-level rule that runs that spend rule over every input of a
  block's non-coinbase transactions, given the coins they spend.
  A separate rule set in `Script/Ext/` models proposed opcodes (`OP_CAT`,
  `OP_CHECKSIGFROMSTACK`, `OP_CHECKCONTRACTVERIFY`, part of `OP_TX`), which
  are not consensus; the consensus rule is unchanged.
- [`Chainstate/`](BtcLean/Chainstate/README.md): The set of spendable
  coins and the single action every transaction performs on it, with the
  accounting identity the supply-limit theorem will be built on.
- [`Consensus/`](BtcLean/Consensus/README.md): The reusable transaction
  requirements, composable height-activated checks, the script flags
  Bitcoin Core applies to each mainnet block, the block
  signature-operation limit, the block's script rule, and guarded transition step that
  block-extension validity composes, with proofs connecting executable
  decisions to the facts the ledger accounting needs.
- [`Impl/`](BtcLean/Impl/README.md): Bitcoin Core’s merkle-root algorithm
  and btcd’s Linux/riscv64 instructions for transaction finality, Script
  tokenization through one-byte returns, and an executed code separator
  agree with their Lean rules on their stated domains.
  The Go source of a btcd fork is checked separately (see
  [What this fork is](#what-this-fork-is)), in
  [`Verification/Btcd/`](Verification/Btcd/README.md): one proof kernel checks
  the finality rule together with its Go proof, and the Script stack, tokenizer,
  lax DER parser, BIP143 sighash, Taproot verification, the opcode handlers,
  `NewEngine` and the execution loop are proved against the Lean rules, and the
  top-level theorem that the fork's `NewEngine` and `Execute` agree with the
  Lean `verifyScript` is proved under stated assumptions, which the directory's
  README lists.
- [`Packed/`](BtcLean/Packed/README.md): A fast packed-byte form of
  every serializer, proved to compute exactly what the specification
  computes and measured at hundreds of times the spec decoder's speed on a
  real mainnet block.
- [`BitVM/`](BtcLean/BitVM/README.md): An abstract model of BitVM's bit
  commitments, with a proof that equivocating on a committed bit yields a
  hash collision.
- [`LeanScript/`](LeanScript/README.md): A separate library for writing
  Bitcoin spending conditions and protocols in Lean, proving properties of
  them, and compiling them to script bytes and signed transactions. See
  [LeanScript](#leanscript) below.

## LeanScript

[`LeanScript/`](LeanScript/README.md) is a Lean library, importable by other
Lake projects, for Bitcoin contracting. You state a condition or a protocol as
a Lean term and prove properties of it. The library compiles the term to
script bytes, a Taproot tree and a signed transaction. Each compilation comes
with a theorem that this repository's spend rule accepts a witness exactly
when the term's meaning holds, or when a named hash collision occurs. It is
separate from the Go-source and binary ladder above: it proves things about
scripts, not about node software. The documentation is a short book: start at
the [package README](LeanScript/README.md) or the
[book index](LeanScript/docs/README.md).

```lean4
policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot
```

The block elaborates to the core term
`.orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot))`.
`vault_spend` proves that every spend accepted through this leaf is signed by
`cold`, or is signed by `hot` in a transaction whose input sequence is a block
count of at least `delay`.

| Layer | What it covers | Status |
| --- | --- | --- |
| (a) Conditions | `Cond` and `Policy` compiled to tapscript, with a satisfier, signing, and an iff theorem against Core's `ExecuteWitnessScript` | Complete for tapscript. Witness v0 bytes are generated, with no proofs |
| (b) Taproot outputs | Trees of leaves, control blocks, an output-level iff theorem, and an assembler whose signed inputs pass the script check | Complete under `CommitmentBinding`, or a named collision |
| (c) State machines | `Machine` and `Compiled` over the extended interpreter (`OP_CAT`, `OP_CHECKSIGFROMSTACK`, `OP_CHECKCONTRACTVERIFY`, part of `OP_TX`), with refinement, completeness and lineage; a counter and a model of [layertree](https://github.com/roasbeef/layertree)'s tree coin (`EXIT_1` at any depth, `JOIN_0`) | Proved for those machines. `JOINK_2` and `UPDATE` are generated, not proved. The opcodes are proposals, not consensus |

Chapters: [getting started](LeanScript/docs/01-getting-started.md),
[conditions](LeanScript/docs/02-conditions.md),
[Taproot outputs](LeanScript/docs/03-taproot.md),
[state machines](LeanScript/docs/04-machines.md),
[proving](LeanScript/docs/05-proving.md),
[layertree](LeanScript/docs/06-layertree.md),
[architecture](LeanScript/docs/07-architecture.md),
[trust and limits](LeanScript/docs/08-trust-and-limits.md).

## Roadmap

The trail toward the larger artifacts is tracked as
[GitHub milestones](https://github.com/ProofOfKeags/btc-verified/milestones),
in dependency order. Each milestone page states its claims precisely and
tracks the work items; in outline:

1. [Consensus guards: transaction and block validity](https://github.com/ProofOfKeags/btc-verified/milestone/1):
   Write down the rules that decide whether a transaction or block is
   valid, and prove that every valid block updates the set of spendable
   coins exactly as specified.
2. [The supply limit theorem](https://github.com/ProofOfKeags/btc-verified/milestone/2):
   Prove that under those validity rules, the total number of bitcoins
   that can ever exist stays below 21 million.
3. [Proof of work and cumulative work](https://github.com/ProofOfKeags/btc-verified/milestone/3):
   Define what it means for a block to prove work, namely the hash target
   its header must meet, and prove how that work adds up along a chain.
4. [The block tree and fork choice](https://github.com/ProofOfKeags/btc-verified/milestone/4):
   Prove that when competing chains exist, Bitcoin's rule for choosing
   between them selects the valid chain backed by the most total work.
5. [The Core transcription track](https://github.com/ProofOfKeags/btc-verified/milestone/5):
   Translate consensus-critical functions from Bitcoin Core's actual
   source code into Lean and prove they satisfy the specification, as is
   already done for its merkle-root computation.
6. [Script: tokenization and the execution core](https://github.com/ProofOfKeags/btc-verified/milestone/6):
   Build a verified interpreter for the core of Bitcoin's Script
   language, and prove the standard payment types accept exactly the
   spends that present a correct signature.
7. [ByteArray transport and the full-chain demo](https://github.com/ProofOfKeags/btc-verified/milestone/7):
   Make the verified components efficient enough for real use, and
   demonstrate it by checking actual Bitcoin mainnet history with them.

## Build

The separate [Lean kernel boundary](Kernel/README.md) adapts this specification
to a small, pinned slice of the public `bitcoinkernel.h` C interface.
`lake build kernel` builds the optional native library; its Lean operations
and transport proofs are part of the default build. This is not yet a complete
kernel replacement or a differential comparison with Core.

With Nix, enter the development shell first:

```
nix develop
```

```
lake exe cache get     # fetch the mathlib cache (first build only)
lake build             # the library, plus the golden vectors and axiom audit
lake test              # block 481824 through the block codec (fetched on first run)
lake lint
lake exe module-audit  # one type per module and instance ownership
```

`lake build` also elaborates `Tests/`: golden vectors that run the verified
decoder over real mainnet bytes (the first Bitcoin payment, the SegWit
activation coinbase, the first SegWit spend, the genesis block, block 170,
and the genesis → block 1 chain link) and an axiom audit that fails the
build if any headline theorem depends on `sorry` or an unexpected axiom.
`lake exe module-audit` checks the compiled library's module discipline.
For project-defined classes, instances live with the target type when that
type belongs to this project, or with the class when the type comes from a
dependency. The checker selects a single type argument and rejects cases
where it cannot determine an owner; it needs no per-instance allowlist.
`lake test` decodes the full SegWit activation block,
fetching it from a block explorer on first run and caching it locally (it is
public chain data, so it is not committed). See `CONTRIBUTING.md` for the
contribution workflow.

## License

Licensed under the Apache License, Version 2.0, which matches the Lean and Mathlib
ecosystem this builds on and carries an explicit patent grant. See
[`LICENSE`](LICENSE).

## About

`btclean` is a fork of `btc-verified`, which is built by Keagan McClelland
([@ProofOfKeags](https://x.com/ProofOfKeags),
[proofofkeags.com](https://proofofkeags.com)), an independent Bitcoin/Lightning
engineer working toward verified cores for the protocol's correctness-critical
surfaces. The Go-source and binary verification work in this fork is by
Olaoluwa Osuntokun ([@roasbeef](https://github.com/Roasbeef)).

The thesis behind the work, why AI-assisted authorship is making formal
verification the defensible posture for protocol engineering, rather than a
luxury, is laid out in
[Formal Vibefication](https://proofofkeags.com/research/2026-05-12-formal-vibefication.html).
