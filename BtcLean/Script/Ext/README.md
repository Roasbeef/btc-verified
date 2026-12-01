# BtcLean/Script/Ext

**The opcodes modelled here are proposals, not consensus.** Bitcoin's
tapscript rule treats their bytes as `OP_SUCCESSx`, and so does `BtcLean`'s
consensus rule (`Script/Spend`, `Consensus/`), which this directory does
not change. `Ext` is a separate rule set, in namespace
`BtcLean.Script.Ext`, for reasoning about covenants built on these
proposals, layertree's CCV0 tier in particular (tapleaf `0xC0`, standard
tapscript plus `OP_CAT`, `OP_TX`, `OP_CHECKSIGFROMSTACK` and
`OP_CHECKCONTRACTVERIFY`). Under the consensus rule every spend of such a
leaf is accepted whatever its witness, because the pre-scan finds an
`OP_SUCCESSx` byte before anything runs.

## What is modelled, and from which texts

| Opcode | Specification | Modelled |
|---|---|---|
| `OP_CAT` | BIP 347, bitcoin/bips `24e96e87` | all |
| `OP_CHECKSIGFROMSTACK` | BIP 348, bitcoin/bips `24e96e87` | all, with BIP340 verification of the message through `Crypto/Secp256k1/Schnorr` |
| `OP_CHECKCONTRACTVERIFY` | BIP 443, bitcoin/bips `24e96e87` | all four modes, the special operand values, the data tweak, the taptweak, the per-input residual and the transaction-wide amount rule |
| `OP_TX` | draft "OP_TX" BIP, Rusty Russell, version 0.1.0 (`rustyrussell/bips`, branch `guilt/varops`) | the selectors `0x10800` (current input's amount) and `0x4300` (one output's amount and scriptPubKey) |

`24e96e87` is the bitcoin/bips commit layertree's specification pins
(`spec/layertree.md`, 4.1 item 7). Each opcode's doc-string in
`Operations.lean` restates its rule.

The opcode bytes are a parameter (`ExtOpcodes`): `layertree` uses the
bytes of layertree's simulator and Go assembler (`OP_CAT 0x7e`,
`OP_TX 0xbf`, `OP_CHECKSIGFROMSTACK 0xcc`, `OP_CHECKCONTRACTVERIFY 0xc1`),
so its golden scripts load unchanged; `bip` uses the bytes the proposals
assign (`0x7e`, `0xbd`, `0xcc`, `0xbb`); `none` enables nothing. A table
can only redefine `OP_SUCCESSx` bytes, and only in tapscript.

## Structure

- `xstep` hands every token whose byte is not enabled to the consensus
  `Interpreter.step` unchanged; an enabled byte runs its opcode in an
  executing branch and is skipped otherwise.
- `xscan` is BIP342's pre-scan with the enabled bytes removed from the
  `OP_SUCCESSx` set.
- `XState` is the consensus `ExecState` plus BIP 443's residual, the log of
  `OP_CHECKCONTRACTVERIFY` checks (`CcvEvent`), and a halt flag for an
  opcode that ends the script with success.
- `TxView` is what the opcodes read: the input index and amount, every
  spent output, every output, and the input's internal key and Merkle
  root. `xVerifyTaproot` takes the last two from the control block.
- `xExecuteWitnessScript`, `xVerifyTaproot`, `xVerifyWitnessProgram`,
  `xVerifyScript` and `xScriptCheck` mirror the consensus functions and
  return the input's log; `xTxCheck` is every input passing plus
  `ccvTxOk` over all inputs' logs.

## Documented choices

- **Undefined `OP_CHECKCONTRACTVERIFY` mode** (BIP 443: "succeed
  validation immediately for the current input"): the whole script of the
  current input succeeds at once, keeping the checks it made before. This
  follows layertree's simulator. The five operands must still be present
  and the mode must be a minimally encoded number of at most four bytes.
- **Numeric operands.** `OP_CHECKCONTRACTVERIFY`'s `<mode>` and `<index>`
  are minimally encoded numbers of at most four bytes, as the BIP requires.
  The `OP_TX` draft is written for tapleaf `0xC2`; in `0xC0` its selector
  and index are read the same way (layertree's assumption [A-5] and its
  simulator).
- **`OP_TX` selectors.** A selector with a bit outside the draft's defined
  bits (`0xFFFFF`) succeeds the script immediately, as the draft says; a
  negative selector fails; every other selector fails here, although the
  draft defines an output for it. Only the two selectors above are modelled.
- **Keys used without a tweak.** As in BIP 443's pseudocode, a `<pk>` used
  with empty data and an empty taptree is not required to be a point on
  the curve.
- **The CCV cost.** BIP 443's sigops budget is a TODO at the pinned commit;
  no validation weight is charged for `OP_CHECKCONTRACTVERIFY`.
- **`OP_CHECKSIGFROMSTACK` order of checks.** The 50-unit charge is taken
  before the key checks, in the order Bitcoin Core's `OP_CHECKSIG` uses;
  BIP 348 lists the key checks first. Only the reported error differs.
- **The transaction-wide amount rule** is evaluated over the inputs' logs
  (`ccvTxOk`) rather than threaded through the inputs;
  `ccvTxOk_iff_sequential` proves the two equal in every input order.

Checked claims:

- Conservative extension: `xExecuteWitnessScript_none`,
  `xVerifyTaproot_none`, `xVerifyWitnessProgram_none`, `xVerifyScript_none`,
  `xScriptCheck_none`, `xTxCheck_none` (the empty table is the consensus
  rule, with empty logs), and `xExecuteWitnessScript_eq_of_tokensInactive`,
  `xrun_eq_of_tokensInactive`, `xscan_eq_of_tokensInactive` (a script with
  no enabled token runs as under the consensus rule, for any table).
- Delegation: `xstep_core` (a token that is not enabled is the lifted
  consensus step), `xstep_ext_exec`, `xstep_ext_skip`, and LeanScript's
  step lemmas for the extended step: `xstep_if_exec`, `xstep_if_exec_inv`,
  `xstep_if_skip`, `xstep_else`, `xstep_endif`, `xstep_one`,
  `xstep_one_inv`, `xstep_verify`, `xstep_verify_inv`,
  `xstep_tapscript_skip`, `xstep_nextByte`, `xstep_of_execute`,
  `xstep_ok_inv`.
- The amount rule: `ccvSequential_iff` (BIP 443's sequential bookkeeping
  succeeds exactly when `ccvEventsOk` holds), `ccvEventsOk_perm`,
  `ccvTxOk_iff_sequential` (any order of the inputs) and
  `ccvTxOk_iff_sequential_events` (any order of all checks).
- Run lemmas (`Run.lean`): `opCat_eq`, `opCat_eq_ok_iff`, `opCsfs_eq`,
  `opTx_inputAmount`, `opTx_outputSingle`, `opTx_eq_ok_cases`, `opCcv_eq`,
  `opCcv_halt`, `opCcv_eq_ok_iff`, `opCcv_default`, `opCcv_deduct`,
  `opCcv_ignore`, `opCcv_checkInput`, the `ccvAmount_*` lemmas, and the
  step-level `xstep_of_execOp`, `xstep_of_execOp_halted`,
  `xstep_ext_ok_inv`.
- Keys: `ccvKey_eq_bind` (the checked key is BIP 443's data tweak followed by
  BIP341's `tweakPubKey`), `ccvCheck_nums_iff` (with an empty `<pk>` the
  check succeeds exactly when the target is `ccvSpk data taptree`), and
  `ccvSpk_eq_extract` / `ccvSpk_injective_of`: equal `ccvSpk r m` scripts
  give equal `(r, m)`, or a SHA-256 collision on `NUMS ‖ r`, a `TapTweak`
  collision, or a collision of the two-scalar key map (`KeyMapCollision`),
  at the two computations' inputs. The key-map disjunct stands for the
  elliptic-curve part (a discrete-logarithm relation for NUMS or a linear
  relation among the hash outputs); deriving that relation needs the group
  law, which `Crypto/Secp256k1` does not provide.

Tests (`Tests/ExtInterpreter.lean`): differential vectors from layertree's
own artifacts. Transactions built by layertree's Go code
(`go test ./txn -run TestTransitionsEndToEnd` with `LAYERTREE_TXN_DUMP`)
run through `xExecuteWitnessScript` under the layertree table, with real
BIP341 signature hashes from the decoded transaction, and then through the
transaction-level rule; layertree's simulator gives the expected verdict.
24 cases are embedded (23 dense depth-4 CCV0 spends, one per kind of
transition, among them layertree's negative `REWRITE_R_1 reclaim under
assign`, which passes its own script and fails the amount rule; and one
witness with a mutated Merkle-path element). The consensus rule accepts
every one of them, the negatives included: that is the `OP_SUCCESSx` gap
this directory exists to close. The transaction-level rule is also run on
logs of two inputs sharing an output. The 23 golden dense depth-4 CCV0
scripts (`spec/golden.json`) have the golden tapleaf hashes and read to
their end under the extended pre-scan.

## Not modelled

- BIP 441's restored opcodes and arbitrary-length numerics (tapleaf
  `0xC2`), and BIP 440's varops budget;
- `OP_TX` selectors other than the two above, and collation;
- `OP_TWEAKADD`, the elliptic-curve opcodes, `OP_INTERNALKEY` and the
  other opcodes of layertree's FULL, MID and MIN tiers;
- any cost for `OP_CHECKCONTRACTVERIFY` (a TODO in BIP 443);
- policy rules (MINIMALDATA, standardness).

Why it matters: covenant protocols built on these proposals can only be
reasoned about against their proposed semantics. With the extension a
separate, parameterised rule whose empty instance is provably the
consensus rule, a theorem about such a protocol states exactly which
proposals it assumes, and nothing about Bitcoin's actual rule changes.
