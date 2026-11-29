---
name: lean-profiling
description: Locate expensive Lean declarations or tactics in a btc-verified proof leaf and measure a proposed improvement using the pinned toolchain.
---

# Profile a proof leaf

Build the leaf once to prepare its dependencies. From the repository root, run the file directly under Lean so a warm Lake cache cannot skip elaboration. Replace the example module and path with the leaf under investigation.

```sh
lake build BtcVerified.Serialize.Codec
lake env lean -DElab.async=false -Dtrace.profiler=true -Dtrace.profiler.threshold=20 \
  BtcVerified/Serialize/Codec.lean
```

The trace names declarations and nested elaboration steps. Start with the largest span, then inspect the tactic or definition inside it. A large simplifier span can indicate repeated unfolding. Kernel checking time can come from a large proof term or reduction of generated data. Lower the threshold to see shorter spans.

For a before-and-after comparison, use the same source file, toolchain, dependency cache and profiler options. Record both measurements and the exact command. Compare several runs before making a wall-clock performance claim. Finish with the ordinary build and axiom audit so the measured edit is checked under the project settings. [Repository checks](../../../AGENTS.md)

Adapted from Verified Garbage’s local declaration profiling workflow. [Pinned upstream skill](https://github.com/pyca/verified-garbage/blob/9fe758e50b802b78984a2387442ca42632e51ffe/.agents/skills/lean-profiling/SKILL.md) · [License](../LICENSE.verified-garbage)
