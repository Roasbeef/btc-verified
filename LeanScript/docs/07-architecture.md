# 7. Architecture

This chapter shows how the modules stack on `BtcLean`, how a condition or a
machine becomes bytes and a signed transaction, and how a proof runs the
other way. Earlier chapters explain each piece. This one shows how the pieces
connect.

## Layers on `BtcLean`

`BtcLean` supplies the specification: the consensus spend rule
(`BtcLean/Script/Spend`, `Interpreter`, `Taproot`, `Sighash`), the secp256k1
and SHA-256 implementations, the transaction codec, and `BtcLean/Script/Ext`,
the extended interpreter for proposed opcodes. LeanScript never changes
`BtcLean`. It states its theorems against it.

```mermaid
flowchart TB
    subgraph bl["BtcLean (the specification)"]
        rule["consensus rule: verifyScript, scriptCheck"]
        ext["extended rule: xTxCheck, ExtOpcodes"]
        crypto["SHA-256, secp256k1, codec"]
    end
    subgraph a["Layer a: conditions"]
        cond["Cond, Policy, Primitive"]
        corr["Correctness, Leaf, Sign"]
    end
    subgraph b["Layer b: Taproot outputs"]
        tree["TapTree, LeafSpec, TapOutput"]
        spend["OutputSpend, OutputSatisfy"]
        asm["InputPlan, Assemble"]
    end
    subgraph c["Layer c: machines"]
        xl["TaprootRun, XLeafSpec, XOutput"]
        mach["Machine, Compiled, Refinement, Lineage"]
        runs["XRun, XSteps, XMacro, Abs"]
        ex["Examples, Layertree"]
    end
    cond --> corr --> tree --> spend --> asm
    corr --> rule
    spend --> rule
    xl --> spend
    xl --> ext
    runs --> ext
    mach --> xl
    ex --> mach
    ex --> runs
    crypto --> rule
    crypto --> ext
```

## Module map

| Module | Layer | Contents |
|---|---|---|
| `Out`, `Backend`, `Env`, `Offer`, `Material` | a | stack shape, dialect, the spend's answers, what a spend offers, what a signer holds |
| `Tokens`, `Run` | a | token encoding and token-run facts |
| `Primitive`, `Cond`, `CondMeaning`, `CondRun` | a | the primitive record, the combinators, `Eval` and `Holds`, the run lemmas `Cond.run_complete` and `Cond.run_sound`, which say what a script does to the stack |
| `Std/` | a | the standard primitives `Prim` and their run lemmas (`PkRun`, `HashRun`, `LockRun`, `ThreshRun`) |
| `Correctness`, `Leaf`, `Policy`, `Sign`, `Bip340` | a | the iff theorem, the Taproot leaf theorem, `Policy`, signing, a BIP340 signer for tests |
| `TaprootRule`, `LeafSpec`, `CondLeaf` | b | the parameterised rule, the leaf interface and its condition instances |
| `TapTree`, `Huffman`, `TapOutput`, `OutputSpend`, `OutputSatisfy` | b | trees, outputs, control blocks, the output-level theorem, the satisfier |
| `InputPlan`, `Assemble` | b | planned inputs and the transaction assembler |
| `Branches`, `TapBranches` | a, b | policies and outputs of named branches: generic definitions and the lemmas the surface commands instantiate |
| `Surface/` | a, b, c | the surface syntax: `requires`, `policy`, `taproot`, `machine`, `compiled`, `#explain`, `#script` |
| `TaprootRun`, `XLeafSpec`, `XOutput` | c | the rule with a control-block-aware leaf run, extended leaves and outputs |
| `XRun`, `XSteps`, `XMacro`, `Abs/` | c | token runs, per-opcode equations, macro equations, an abstract interpreter |
| `Machine/Machine`, `Compiled`, `Refinement`, `SpendStep`, `Lineage` | c | machines, compilations, refinement and completeness, lineage |
| `Machine/Examples/` | c | the counter |
| `Machine/Layertree/` | c | layertree's scripts, model, leaf proofs and compiled machines (chapter 6) |
| `Examples/` | a, b | `Vault`, `Multisig`, `Htlc`, `TreeVault` |

`LeanScript.lean` imports every module, so `import LeanScript` loads them
all.

## From a condition or machine to a signed transaction

```mermaid
flowchart LR
    c1["Cond / Policy"] -->|"compile"| bytes["leaf script bytes"]
    m1["Machine"] -->|"Compiled.leaf per label"| bytes
    bytes --> tt["TapTree of leaves"]
    tt -->|"root"| mr["Merkle root"]
    ik["internal key"] --> tw["tweakPubKey"]
    mr --> tw
    tw --> q["output key q"]
    q --> spk["scriptPubKey OP_1 q"]
    tt -->|"paths"| cb["control block per leaf"]
    sat["satisfier"] --> sh["leafSighash"]
    sh --> sig["signature from the Signer"]
    sig --> wit["witness: stack, script, control block"]
    cb --> wit
    wit --> asm["assemble"]
    spk --> asm
    asm --> tx["signed Tx"]
```

Steps and where they live:

1. **Leaf bytes.** A condition compiles with `Cond.compile`. A machine's leaf
   per label is an `XLeafSpec` whose script is a hand-written or generated
   token list (`counterScript`, `exitScriptD`, `joinScriptD`).
2. **Tree.** `TapTree.root` hashes the leaves into the Merkle root. For a
   machine, `Compiled.merkleRoot` is the same in every state.
3. **Output key.** `TapOutput.compile` tweaks the internal key by the root.
   For a machine state, the internal key is the NUMS point tweaked by the
   state's commitment (`tweakEmbedData`), so `ccvSpk (commit s) m` is the
   state's scriptPubKey.
4. **Control blocks.** `TapOutput.controls` pairs each leaf with its control
   block (leaf version and parity, internal key, sibling hashes).
5. **Signature hash.** `leafSighash` is the BIP342 hash for a leaf spend.
6. **Signature.** A `Signer` oracle returns the signature. LeanScript does
   not produce signatures itself, except `Bip340.sign` in tests.
7. **Witness.** The satisfier orders the stack items (top first), then
   `Leaf.witness` appends the script and control block. The Machine path uses
   a `Compiled.witness` builder.
8. **Transaction.** `assemble` builds the unsigned body, runs each input's
   producer on it, and returns the SegWit `Tx`.

## From an accepted spend back to a meaning

The proofs run the same pipeline backwards. Each step is a theorem, and each
step either succeeds or names a collision.

```mermaid
flowchart RL
    acc["verifyScript or xTxCheck accepts"] --> cases["key path, script path, or CommitmentCollision"]
    cases -->|"script path"| leaf["a leaf of the tree accepts the stack items"]
    leaf -->|"leaf theorem"| mean["Eval, Holds, or the program leaf's Accepts"]
    mean -->|"layer a"| holds["condition holds for the offer"]
    mean -->|"layer c: refines"| trans["guarded transition, outputs realise it"]
    trans --> ch["Chain: lineage and invariants"]
    cases --> col["named collision"]
    trans --> col
```

| Step | Theorem |
|---|---|
| accepted to cases | `TapOutput.accepted_cases`, `XOutput.accepted_cases` |
| script path to leaf | `TapOutput.mem_controls_or_collision` |
| leaf to meaning | `LeafSpec.sound`; `Cond.eval_of_accepted`; for program leaves `exit_sound`, `counter_sound` |
| meaning to transition | `Compiled.refines` field |
| transitions to chains | `Compiled.refinement`, then `Compiled.lineage` |

## The refinement picture for a machine

```mermaid
flowchart TB
    spend["accepted spend of coin c, Encodes s"]
    spend --> reveal["witness reveals leaf of label l, stack items w"]
    reveal --> acc["leaf Accepts w with log"]
    acc --> guard["Guard l s a (offer of w)"]
    acc --> real["Realises: outputs carry next state, payouts, children"]
    guard --> step["Step s s'"]
    real --> enc["output 0 Encodes s'"]
    step --> reach["Reachable s0 s'"]
    enc --> reach
```

Completeness is the converse: a realised, authorised transition produces the
witness (`Compiled.witness`) that `xVerifyScript` accepts with `Compiled.log`.

## The layertree tree coin

```mermaid
flowchart LR
    start(("start")) -->|"coin encodes well-formed tree t"| tree["Tree t"]
    tree -->|"EXIT_1: leaf at p leaves, amount paid at output 1"| tree
    tree -->|"JOIN_0: operator inserts a node at an empty position"| tree
    tree -->|"EXIT_1 empties the tree"| done(("terminal"))
```

The value invariant: after every step, the coin's value is the tree's total.
The lineage theorem for the combined machine is `layertree_lineageD`
(chapter 6).

## Design decisions

| Decision | Reason |
|---|---|
| Primitives are a parameter of `Cond` | combinator proofs are written once; a new leaf is one record |
| Two meanings, `Eval` and `Holds` | the exact iff needs positional meaning; consumers need a stack-free one |
| The leaf rule is a parameter (`verifyTaprootWith exec`, `verifyTaprootRun`) | the tree theorems apply to the stock rule and the extended rule alike |
| Collisions are disjuncts | no axiom enters the trust base |
| Machine obligations are per leaf (`refines`, `complete`) | the generic theorems are written once; each protocol proves only its leaves |
| Macro-level run lemmas | proof terms stay the size of one macro (chapter 5) |
| Extended opcodes live in `BtcLean/Script/Ext`, not in the consensus rule | the consensus rule is unchanged, and `xTxCheck_none` shows the empty opcode table is the consensus rule |

Next: [8. Trust and limits](08-trust-and-limits.md).
