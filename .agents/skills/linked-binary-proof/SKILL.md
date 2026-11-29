---
name: linked-binary-proof
description: Add a target-specific proof that the instructions in a pinned Bitcoin executable refine an existing Lean consensus rule.
---

# Prove a linked consensus function

1. State the Bitcoin rule independently of the compiler and ISA. Identify the production caller, the observation it uses, and which inputs that caller must supply. A Script spend check needs constructor errors as well as execution results.
2. Pin the source, toolchain, target settings and whole executable digest. Recover the symbol from a file-backed executable segment. For indirect calls, also bind the dispatch entry and any function descriptor. For a table initialized at startup, distinguish its file contents from the pointer the running program reads.
3. Describe the actual ABI. Include the return PC, input representation, writable regions and the memory and registers the caller can observe. Express the result as a finite execution of the fetched instructions. A theorem about reaching an internal PC can serve as a lemma for the caller.
4. Compose proofs at calls and loops. Record which runtime paths, allocation behavior or machine conditions still require a contract. Register each target separately against the same rule. A RISC-V instruction proof identifies one binary and ISA.
5. Replay the artifact binding and the headline theorem. Check a discriminating input with a separate implementation or emulator. For a negative control, change a legal instruction and its decode annotation together. Confirm the changed instruction executes and that the semantic proof fails where the behavior diverges.

Use the repository’s leaf registration and axiom audit for the final theorem. Keep the artifact digest, actual replay commands and remaining caller obligations beside the proof. [Repository conventions](../../../AGENTS.md)

Adapted from Verified Garbage’s primitive registration workflow for linked Go and C++ executables. [Pinned upstream skill](https://github.com/pyca/verified-garbage/blob/9fe758e50b802b78984a2387442ca42632e51ffe/.agents/skills/adding-a-primitive/SKILL.md) · [License](../LICENSE.verified-garbage)
