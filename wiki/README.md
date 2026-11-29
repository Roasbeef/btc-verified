# Bitcoin verification wiki

Start with the [code tour](../docs/code-tour.md) for a walk from a serialized transaction to a return instruction in btcd. Use the [current handoff](../docs/next.md) to pick up the next proof.

| Question | Where to read |
| --- | --- |
| How do Goose and Perennial turn an unchanged Go function into a claim about Bitcoin? | [Walkthrough](../docs/code-tour.md) · [Generated finality helper](../Verification/Btcd/BtcdGoose.lean#L145) · [Source proof and replay](../Verification/Btcd/README.md) |
| Which Bitcoin rule can we prove all the way to a machine return? | [RISC-V finality](../Verification/Btcd/RiscV/README.md) · [Return theorem](../BtcVerified/Impl/Btcd/RiscV/Proof.lean#L291) |
| Which parts of a Script spend can we prove today? | [Script VM proof map](../Verification/Btcd/ScriptVM/README.md) · [Transaction validation boundary](../BtcVerified/Consensus/ApplyChecked.lean) |
| When can a Tapscript spend succeed with a malformed push in its leaf? | [Walk through the bytes](../BtcVerified/Script/README.md#tapscript-success-opcodes) · [Linked scanner, opcode map and returns](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) · [Replay in btcd and Bitcoin Core](../Verification/Btcd/ScriptVM/opsuccess/) |
| How does the binary distinguish two opcodes with the same hash tag? | [Key comparison and mutation](../Verification/Btcd/RiscV/successscan/) · [Lookup proof map](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan) |
| Where do the instruction semantics come from, and what can we share with Verified Garbage? | [Comparing the ISA models](isa-models.md) · [Machine and ABI assumptions](../Verification/Btcd/RiscV/architecture.md) |
| Why start on RISC-V, and what would an amd64 or Bitcoin Core proof reuse? | [Roadmap and target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Decision register](../Verification/Btcd/decisions.md) |
| How will the independent Script rule and binary proof advance in parallel? | [Two-track issue](https://github.com/Roasbeef/btc-verified/issues/4) · [Loom proof-swarm pilot](https://github.com/Roasbeef/btc-verified/issues/3) · [Current handoff](../docs/next.md) |
| Would static allocation remove the Go runtime proof? | [Static btcd pilot](https://github.com/Roasbeef/btc-verified/issues/2) · [Script VM runtime surface](../Verification/Btcd/ScriptVM/README.md#reducing-the-linked-runtime-surface) · [Artifact decision](../Verification/Btcd/decisions.md#d2--share-the-bitcoin-rule-and-verify-each-executable) |
| What actually ran, what changed, and how can I reproduce it? | [Dated lab notebook](../Verification/Btcd/log.md) · [Executable replay](../Verification/Btcd/RiscV/README.md#rebuild-and-verify) · [Mainnet block fixture](../Tests/BlockFixtures.lean) |

The [repository index](../README.md#current-proof-leaves) covers the other proof modules, including serialization, hash commitments, activation and BitVM. Each directory lists its checked theorems. Dated observations belong in the notebook, current work in the handoff, and choices with their rationale in the decision register.
