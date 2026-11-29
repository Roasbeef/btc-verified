---
name: proof-performance
description: Control Lean elaboration and kernel work when symbolic instruction traces, table certificates, or bit-level proofs grow expensive.
---

# Keep instruction proofs tractable

Use a small-step theorem to consume one decoded instruction. Split a long trace at a branch, call, loop header or observable state update. State the continuation in terms of the few registers and memory regions the next block reads. This prevents a simplifier from expanding the entire remaining execution at each step.

When several inputs follow the same instructions, prove that path once with symbolic values. Prove the preservation of disjoint reads once and reuse it across stores. Keep closed arithmetic and instruction decodes separate from hypotheses about a symbolic heap.

For an authenticated finite table, check the correspondence between the extracted words and the independent rule once. Reuse that theorem during symbolic execution. A bounded kernel check over the index type works well for small domains. If a large enumeration hits the recursion limit, partition it into smaller indexed checks and measure the result. Preserve the byte-to-rule equality and the project's axiom audit when changing the proof.

Import the tactic or lemma module the proof uses. To compare alternatives, compile the same leaf with the pinned toolchain and warm dependencies. Check the dependent headline theorem after the change. [Repository build and audit](../../../AGENTS.md)

Adapted from Verified Garbage’s experience with kernel evaluation and symbolic execution. [Pinned upstream skill](https://github.com/pyca/verified-garbage/blob/9fe758e50b802b78984a2387442ca42632e51ffe/.agents/skills/proof-performance/SKILL.md) · [License](../LICENSE.verified-garbage)
