# 4. State machines

Layer (c) describes a protocol as a state machine, compiles it to a tree of
program leaves, and proves that the chain of accepted spends of a coin is a
run of the machine.

**The opcodes involved are proposals, not consensus.** Under Bitcoin's
tapscript rule (and `BtcLean`'s) every leaf in this layer is accepted
whatever its witness, because its proposed opcodes are `OP_SUCCESSx` bytes.
Every theorem here is about the extended rule set in `BtcLean/Script/Ext`
(`xTxCheck`, under an opcode table such as `ExtOpcodes.layertree`) and says
so in its statement.

## Start from an example: a counter

The smallest machine: a coin carries a count `n` and an amount. A key holder
may spend it to a coin with count `n + 1` and the same amount. The leaf is
`Machine/Examples/CounterLeaf.lean`:

```
<key> OP_CHECKSIGVERIFY                        -- authorised by key
OP_DUP -1 0 -1 -1 OP_CHECKCONTRACTVERIFY       -- the input is ccvSpk(x, m)
OP_1ADD 0 0 -1 0 OP_CHECKCONTRACTVERIFY        -- output 0 is ccvSpk(x+1, m),
                                               --   default amount semantic
0x010800 OP_TX                                 -- the input's amount
0 0x4300 OP_TX OP_DROP OP_EQUAL                -- equals output 0's amount
```

The witness is `[sig, x]` (top first). The coin's state lives in its
scriptPubKey: it is data for `OP_CHECKCONTRACTVERIFY` (CCV, BIP 443). The input
check proves the spent coin is `ccvSpk x m`, where `m` is the Merkle root of
the script tree. The second CCV forces output 0 to be `ccvSpk (x+1) m`.

`ccvSpk data m` is P2TR (pay-to-Taproot) of the NUMS point tweaked by `data` with BIP 443's
data tweak and then by `m` with BIP341's tweak. For empty data it is the
NUMS point tweaked by `m` only.

## The machine

`Machine/Machine.lean`. A `Machine` is:

| Field | Meaning |
|---|---|
| `State`, `Label`, `Arg ℓ` | states, transition labels, per-label argument types |
| `Guard ℓ s a offer` | transition `ℓ` with argument `a` is allowed from `s` for a spend making `offer` (signatures, lock times) |
| `next ℓ s a` | the next state, or `none` for a terminal transition (output 0 is then unconstrained) |
| `outs ℓ s a` | outputs the transaction must have, by index (payouts) |
| `value s`, `commit s` | the amount a coin of the state carries, and the data it commits to |
| `children ℓ s a` | further coins of the machine the transition creates, by output index (none by default) |

The counter (`Machine/Examples/Counter.lean`):

```lean
def counterMachine : Machine where
  State := Nat × UInt64
  Label := Unit
  Arg _ := Unit
  Guard _ s _ offer := offer.signed key ∧ s.1 + 1 < 2 ^ 31
  next _ s _ := some (s.1 + 1, s.2)
  outs _ _ _ := []
  value s := s.2
  commit := counterCommit
```

`counterCommit s` is the script number `n + 1`, never empty, so the data
tweak always applies.

Definitions on a machine `M`:

| Name | Meaning |
|---|---|
| `M.Encodes m c s` | coin `c` encodes state `s` under Merkle root `m`: its scriptPubKey is `ccvSpk (commit s) m` and its value is `value s` |
| `M.Realises m ℓ s a outputs` | output 0 encodes the next state (unless terminal), the required outputs are present, and each child is encoded at its index |
| `M.Step s s'` | some guarded transition goes to `s'` (next state or a child) |
| `M.Reachable` | reflexive-transitive closure of `Step` |
| `Machine.reachable_inv` | an invariant preserved by every step holds of every reachable state |

## Compile: `Compiled`

`Machine/Compiled.lean`. A `Compiled ops M` realises `M` on chain:

- `leaf ℓ`: a program leaf per label (an `XLeafSpec ops`);
- `tree`: a script tree over labels, with `depth_le : tree.depth ≤ 128`; its
  Merkle root `merkleRoot` is the same in every state;
- `Collision ℓ s ctx stack`: the named hash collisions a spend can exhibit,
  instance specific;
- `witness`, `Authorised`, `log`: the witness builder, when it is guaranteed
  to succeed (who signs, lock times), and the log of CCV checks the
  transition returns;
- two obligations per leaf, which the instance proves:
  - `refines`: if the leaf accepts stack items with a log, for a spend of a
    coin that encodes `s`, then some argument makes the guard true for the
    spend's offer and the outputs realise the transition, or `Collision`
    holds;
  - `complete`: a realised, authorised transition has stack items the leaf
    accepts, with the transition's log.

The counter discharges them in `counter`. Its one named collision is: the
data the witness proves the input against differs from the state's
commitment while `ccvSpk` agrees, a collision of `d ↦ ccvSpk d m`.
`Ext.Collision.ccvSpk_eq_extract` splits it into SHA-256, `TapTweak` and
key-map collisions (`KeyMapCollision`, which stands for the elliptic-curve
part).

The state's output is the `XOutput` with internal key
`tweakEmbedData NUMS (commit s)` and the tree (`Compiled.output`).
`Compiled.encodes_compile` shows a coin encoding `s` is that output's
`OP_1 <q>`, given that `q` is a true stack element.

### The tree layer under the extended rule

The tree layer under the extended rule is in `TaprootRun.lean`,
`XLeafSpec.lean` and `XOutput.lean`. `verifyTaprootRun lift run` is BIP341's
rule with a leaf run that receives the parsed control block, so the leaf can use
the internal key and Merkle root. The stock `verifyTaprootWith exec` and the
extended `xVerifyTaproot ops` are both instances, by `rfl`
(`verifyTaprootWith_eq_verifyTaprootRun`, `xVerifyTaproot_eq_verifyTaprootRun`).
An `XLeafSpec ops` is a tapscript leaf of the extended rule whose acceptance
predicate relates the spend, the input's internal key and Merkle root, the
stack items and the log of CCV checks.

An `XOutput ops` commits exactly as
the stock output with the same bytes (`toStock`, via `TapTree.map`), so
chapter 3's commitment theorems apply unchanged.
`XOutput.accepted_cases` and `xScriptCheck_cases` are the output-level
theorem for extended outputs: a spend accepted with a log is a key-path spend
with the empty log, a script-path spend of a leaf accepted with that log, or
a commitment collision.

## The generic theorems

### Refinement

`Compiled.refinement`. Suppose input `i` spends a coin that `Encodes` state
`s`, and:

- the transaction passes `xTxCheck flags ops` (every input under the
  extended rule, and BIP 443's transaction-wide amount rule over all inputs'
  logs);
- WITNESS and TAPROOT are active, and every leaf's `Pre` holds;
- `coins.length` equals the input count, and the coins are the inputs';
- the witness is not a key-path spend (`NoKeyPathSpend`).

Then the witness reveals the leaf of some label with stack items for which
some argument makes the guard true for their offer and the outputs realise
the transition (`Compiled.Transition`), or the spend exhibits
`Compiled.SpendCollision`: the instance's `Collision` for that leaf and
those items, or a commitment collision of the state's output.

### Completeness

`Compiled.completeness`. For every label in the tree, state encoded by the
spent coin and argument: if the outputs realise the transition and
`Authorised` holds, the builder's stack items with the leaf script and its
control block are accepted by `xVerifyScript` on the coin, returning the
transition's log, given an output key that is true as a number (an output key
that casts to false makes the coin unspendable under Bitcoin Core's rule).

### Lineage

`Machine/Lineage.lean`. `Chain ops flags c steps c'` says `steps` is a chain
of transactions from the coin `c` to the coin `c'`: each step's input spends
the current coin, the transaction passes `xTxCheck`, the input's witness is
not a key-path spend, the coins are the transaction's inputs', and the next
coin is output 0.

`Compiled.lineage`: from a coin encoding `s₀`, along any such chain, the last
coin encodes a state reachable from `s₀`; or some step made a terminal
transition from a reachable state; or some step exhibits a `SpendCollision`
for a reachable state its spent coin encodes. These two escapes form
`Compiled.Escape`. Every disjunct is pinned to the chain's own transactions.

`Compiled.lineage_inv`: an invariant of the abstract machine (true of `s₀`,
preserved by every step) holds of the state the last coin encodes, with the
same two escapes.

```mermaid
flowchart TB
    subgraph abs["abstract machine"]
        s0["s0"] -->|"Step"| s1["s1"]
        s1 -->|"Step"| s2["s2"]
    end
    subgraph chain["chain of accepted spends"]
        c0["coin c0"] -->|"tx 1: xTxCheck passes"| c1["coin c1 = output 0"]
        c1 -->|"tx 2: xTxCheck passes"| c2["coin c2 = output 0"]
    end
    c0 -. "Encodes" .-> s0
    c1 -. "Encodes" .-> s1
    c2 -. "Encodes" .-> s2
    c2 --> esc["or: terminal step, or SpendCollision"]
```

### Children and several inputs

A transition may create child coins of the machine at given outputs
(`Machine.children`; `Realises` requires each to be encoded there, and `Step`
includes them). `Compiled.lineageAt` follows any chosen output along a
`ChainAt`; an escape is then a step whose chosen output is no protocol coin
of the transition (`EscapeAt`). `Compiled.refinement_inputs` is the
refinement for every protocol input of one transaction at once.

## The counter, end to end

`Machine/Examples/` proves:

| Theorem | Statement |
|---|---|
| `counter_sound`, `counter_complete` | the leaf against the extended interpreter (input check, default-mode output check of the next commitment, `OP_TX` amount equality) |
| `counter` | the `Compiled` obligations, with the collision of `d ↦ ccvSpk d m` at the witness's data and the state's commitment |
| `counter_reachable` | in the abstract machine every reachable state has a count at least the start's and the start's amount |
| `counter_refinement` | `Compiled.refinement`, instantiated (completeness is available as `Compiled.completeness` of `counter`; there is no separate `counter_completeness` theorem) |
| `counter_lineage` | along any chain of accepted spends from a coin encoding `(n₀, v₀)`, the last coin encodes a state with count at least `n₀` and amount `v₀`, or some step exhibits a collision for a reachable state its spent coin encodes |

`counter_lineage` has no terminal escape because the counter has no terminal
transition. Its proof is the generic lineage theorem plus `counter_reachable`.

Using it from another file:

```lean
import LeanScript
open BtcLean.Script.Ext LeanScript LeanScript.Machine.Examples

example (key : List UInt8) (hk : key.length = 32) :
    Compiled ExtOpcodes.layertree (counterMachine key) := counter key hk
```

## Check it on chain

`Tests/LeanScriptMachine.lean` builds a coin of the counter at `(0, 100000)`
(its `ccvSpk` under the counter tree's root, with a real BIP 443 data tweak
and BIP341 tweak) and spends it with an assembled transaction whose witness
carries a real BIP340 signature over the leaf's signature hash, the
commitment, the leaf script and its control block. Output 0 is the coin of
`(1, 100000)`. A second transaction spends that output to `(2, 100000)`:

```lean
#guard verdict tx1 == some true
#guard verdict tx2 == some true
-- Skipping a count is rejected.
#guard verdict (do let out ← stateOut (2, 100000); step (0, 100000) ⟨0, 0⟩ [41] out) == some false
-- Changing the amount is rejected.
#guard verdict (do let out ← stateOut (1, 99000); step (0, 100000) ⟨0, 0⟩ [41] out) == some false
```

`verdict` runs `xTxCheck Flags.all ExtOpcodes.layertree`. A foreign signer is
rejected too. Under the consensus rule (`ExtOpcodes.none`) the same spend is
accepted whatever its witness.

## Where the hard part is

The generic theorems take two obligations per leaf. For the counter they are
a few dozen lines. For a leaf of several hundred opcodes they are the work of
chapters 5 and 6: proving the script, opcode by opcode and macro by macro,
against the extended interpreter.

Next: [5. Proving](05-proving.md).
