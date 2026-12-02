# 5. Proving

This chapter shows how to state and prove properties with LeanScript, from a
condition up to a machine, and then how the proofs about whole scripts are
built.

## Proving a property of a condition

State the property in terms of `Holds` or of the witness, and apply the
iff theorem in the accepted direction. `vault_spend`
(`Examples/Vault.lean`) says every spend accepted through the vault leaf is
signed by `cold`, or signed by `hot` with the delay met. Its proof is two
steps:

```lean4
  have hholds := holds_of_verifyTaproot (vault cold hot delay)
    (vault_wellFormed hc hh (by omega)) hcltv hcsv ctx hcb hversion hpath h
  rcases hholds with hcold | ⟨hrel, hhot⟩
  · exact .inl hcold
  · exact .inr ⟨hhot, checkSequence_blocks hd hrel⟩
```

1. `holds_of_verifyTaproot` turns the accepted spend into `Cond.Holds` of the
   condition for the offer of the stack items. For `orIf` and `andThen`,
   `Holds` unfolds to `∨` and `∧` over the primitives.
2. The primitive facts are then ordinary lemmas. `checkSequence_blocks`
   turns "the relative lock time check passed for `delay < 2 ^ 16`" into the
   transaction version, the sequence type bit and the block count.

The recipe: pick the `Holds` consequence, unfold it, and prove the facts about
the spend (lock times, versions) that the primitive's check implies. The
theorem needs no knowledge of the script bytes.

To prove something about the bytes, use the computed bounds. For a concrete
policy `decide +kernel` closes `size`, `sigChecks` and `peak` (chapter 1).

## Proving a property of a Taproot output

Use `TapOutput.holds_of_verifyScript`. Its conclusion is a key-path spend or
a leaf whose `Holds` is true. `treeVault_spend` does this:

```lean4
  rcases TapOutput.holds_of_verifyScript hc hbind hwitness htaproot hpre h with
    hkey | ⟨leaf, hl, stack, hholds⟩
  · exact .inl hkey
  · rw [leaves_treeVault] at hl
    ...
```

Then case on which leaf (`leaves_treeVault` lists them) and reuse the leaf's
`Holds`. The hypotheses you must supply are `d.compile = some (odd, q)`,
`d.CommitmentBinding`, the flags, and `Pre` for each leaf.

Options for the collision hypothesis:

| You want | Use |
|---|---|
| to assume no second preimage | `TapOutput.CommitmentBinding d` and `holds_of_verifyScript` |
| to keep the collision visible | `TapOutput.accepted_cases`, whose third disjunct is a `CommitmentCollision` |
| to know the key path is not used | `scriptPath_of_verifyScript` with `¬ KeyPathAccepts ctx witness q` |

## Proving a property of a machine

1. Define the abstract `Machine` (states, guards, next states, values).
2. Prove the invariant on the abstract machine alone, with
   `Machine.reachable_inv`. `counter_reachable` is:

   ```lean
   theorem counter_reachable {s₀ s : Nat × UInt64}
       (h : (counterMachine key).Reachable s₀ s) : s₀.1 ≤ s.1 ∧ s.2 = s₀.2 :=
     Machine.reachable_inv (M := counterMachine key) (fun s => s₀.1 ≤ s.1 ∧ s.2 = s₀.2)
       ⟨le_rfl, rfl⟩ (fun s s' ⟨h₁, h₂⟩ ⟨_, _, _, _, hn⟩ => ... ) h
   ```

3. Build a `Compiled` for it (the hard part, below).
4. Transfer the invariant to chains of spends with `Compiled.lineage_inv`, or
   keep the escapes explicit with `Compiled.lineage`. `counter_lineage` and
   `layertree_lineageD` are examples.

The result has the form "the last coin encodes a state with the invariant, or
a step was terminal, or a step exhibits a named collision". Chapter 4 states
the escapes.

## Proving a program leaf

A `Compiled` needs, per leaf, a theorem that the leaf's script run under the
extended interpreter accepts exactly when an `Accepts` predicate holds. The
leaf is a script of tens to hundreds of opcodes with data-dependent control.
The library does not evaluate the whole script. It proves it in pieces.

### Three kinds of run lemma

**Token runs** (`XRun.lean`). `xrunTokens` folds the extended step over a
token list. `xrunTokens_append` runs a concatenation in sequence.
`xrun_encodeTokens` shows that running encoded bytes is running the tokens.
`xExecuteWitnessScript_eq_ok_iff` derives acceptance from the token run: the
size limits hold, and the run either halts or ends with every conditional
closed and one true element. `xscan_encodeTokens` shows that direct tokens
with no undefined `OP_SUCCESSx` pass the pre-scan.

**One opcode** (`XSteps.lean`). For each opcode a leaf uses, an equation for
`xstep` on its token in an executing tapscript branch, whose right side is a
match on the stack. Examples: `xstep_pushData`, `xstep_shuffle`, `xstep_pick`,
`xstep_roll`, `xstep_equalVerify`, `xstep_sha256`, `xstep_checkSigVerify`,
`xstep_checkLockTimeVerify`, and `xstep_active` for an enabled proposed
opcode.

**One macro over a general state** (`XMacro.lean`, `Machine/Layertree/`). A
lemma about a group of opcodes on an arbitrary state `s`, described only by
hypotheses: its stack, that it executes, and that it has not halted. The
result is `xmk s stack alt conds k`, the state `s` with a new stack, altstack
and open conditionals and the position advanced by `k`.

The one-opcode equation serves both directions. Given the stack shape, it
gives the post-state (completeness). By case analysis on the stack, it gives
the shape a successful step implies (soundness).

### Macros

A layertree script is built from macros (`midExitAuth`, `ccv0Pay`,
`midLevel`, and so on). Each has a soundness lemma and a completeness lemma:

- soundness: a successful run through the macro implies its checks hold, and
  extends the known stack prefix where the macro accesses deeper items;
- completeness: its checks make the run equal the run of the rest from the
  post-state.

`xmk_xmk` flattens nested `xmk`, so chaining macros keeps terms small. The
leaf lemma (`exit_sound`, `exit_complete`) runs the macro lemmas in sequence.
Names: `padz_sound`, `nonneg_sound`, `exitAuth_sound`, `pay_sound`,
`leafJoin_sound`, `level_sound`, `checkOld_sound`, `final_sound` and their
`_complete` partners (`Machine/Layertree/`).

### Why whole-script evaluation is avoided

`Abs/AStep.lean` is a verified abstract interpreter. `astep_spec` and
`arun_spec` prove it exact for the opcodes a layertree-style leaf uses, and
`xExecuteWitnessScript_eq_ok_iff_arun` derives acceptance from an abstract run.
It evaluates fast by rewriting: the 21-token counter leaf flattens to a
conjunction of guards in seconds.

The kernel check of the accumulated
rewriting proofs, however, grows quickly with the number of data-dependent
steps (minutes past a dozen tokens with a witness-read number). So the leaves
proved so far use the step equations directly, and the abstract interpreter's
correctness theorems stand on their own. With macro lemmas the proof
terms stay the size of one macro, and the depth-2 `EXIT_1` leaf (474 tokens)
is about a minute of elaboration in all.

## Collisions are disjuncts, not axioms

No theorem in the library assumes a hash is collision resistant. A statement
that needs it carries a disjunct instead:

| Where | The disjunct |
|---|---|
| layer (b) | `CommitmentCollision`: a second (internal key, Merkle root) pair for the output key, or a tagged-hash collision between the control block's walk and the tree |
| layer (c), per instance | `Compiled.Collision`, for example a collision of `d ↦ ccvSpk d m` at two data, which `ccvSpk_eq_extract` splits into SHA-256, `TapTweak` and key-map collisions |
| layertree | `NodeCollision`, `LeafCollision`, `EmptyLeafHash`, and the CCV collision (chapter 6) |

The collision vocabulary is `Collision h a b` from `BtcLean/Crypto/Collision.lean`:
the two inputs are distinct and have the same image. It is stated at the
specific inputs the spend gives rise to. A consumer who accepts collision
resistance for the hash can discharge the disjunct. A consumer who does not
keeps a theorem that is true as stated.

Two limits on how tightly the disjuncts are pinned (chapter 8 repeats
them):

- The `Compiled` events (`Collision`, `SpendCollision`, and the CCV collision
  in `Escape`) are stated at the chain's own transactions and items.
- layertree's hash events (`NodeCollision`, `LeafCollision`, `EmptyLeafHash`)
  are stated as existence of colliding messages under the node or leaf tag,
  not pinned to the spend's items.

## Differential tests against layertree

Proofs say the Lean model of the script is right. Tests say the model matches
the Go code it transcribes. Both are needed because the script generators in
`Machine/Layertree/` are transcriptions of layertree's Go builders
(`script/mid.go`, `script/ccv.go`).

| Check | Where |
|---|---|
| The generator's bytes equal the Go builder's output | `exit1Script_depth2`, `exit1Script_depth4` (theorems); `join0Script_depth2`, `join0Script_depth4` (theorems); `#guard`s for `exitScriptD`, `joinKTokens`, `updateTokens` in `Tests/LeanScriptMachine.lean` |
| The extended interpreter agrees with layertree's simulator | `Tests/ExtInterpreter.lean`: 24 cases from layertree's transaction dump (`go test ./txn -run TestTransitionsEndToEnd` with `LAYERTREE_TXN_DUMP`), each run with real BIP341 signature hashes; the verdict must equal the simulator's (`tools/replay_txn_dump.py`) |
| The proved leaf accepts and rejects what Go built and signed | depth-2 `EXIT_1` spends and depth-2 and depth-4 `JOIN_0` spends from layertree's builder (`Tests/ExtInterpreter/VectorsDepth2.lean`, `VectorsJoin.lean`) are run against the proved script, with the expected verdicts and logs |
| The model's constants are the script's | the tag prefixes, `Node.emptyAt 2` and `Node.emptyAt 4` against `emptyHash2`, `emptyHash4` |

The dumps include negative cases: a mutated Merkle-path element, mutated sum,
hash and direction items, and an eviction whose lock-time item is the
negative zero `[0x80]`. The consensus rule accepts every embedded spend,
negatives included, because the leaves contain `OP_SUCCESSx` bytes. That is
asserted by `#guard cases.all fun c => c.consensusVerdict`.

A mismatch between model and Go would show up as a failed `#guard` when the
test library is elaborated, which `lake build` does.

## Extending the library

A new primitive for layer (a) supplies a `Primitive` record (chapter 2). The
run lemmas may use `runTokens`, `run_encodeTokens` (`Run.lean`) and the
single-step facts in `BtcLean/Script/Interpreter/Properties.lean`
(`step_tapscript_exec`, `step_of_execute`, `step_ok_inv`, and others). The
combinators' proofs use only `step_if_exec` and `step_if_exec_inv`,
`step_if_skip`, `step_else`, `step_endif`, `step_one` and `step_one_inv`,
`step_verify` and `step_verify_inv`, `step_tapscript_skip` and
`step_nextByte`. An extended interpreter must re-prove that list. The
extended versions already exist as `xstep_if_exec`, `xstep_else` and so on in
`BtcLean/Script/Ext`.

Next: [6. layertree](06-layertree.md).
