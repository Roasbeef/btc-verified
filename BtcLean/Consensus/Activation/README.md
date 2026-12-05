# BtcLean/Consensus/Activation

Deployment composition keeps applicability outside individual requirements.
Every assembled `Rule` contains a predicate, an executable checker, and a
proof of their equivalence. These are selected obligations, not a claim of
complete Bitcoin block validity. Historical activation thresholds are supplied
explicitly; accepting a threshold does not apply its rule before that height.

### `BtcLean.Consensus.Activation.Height`

`Rule.atHeight` gates an existing requirement using a candidate-height
projection. Its threshold is inclusive. The requirement itself has no
deployment flag, and the input type can carry any context it needs.

Checked claims:

- `Rule.atHeight_check_before`: the gate accepts below its threshold.
- `Rule.atHeight_check_of_le`: from the threshold onward it runs the requirement.

Why it matters: a known historical activation can be expressed before adding
signaling or a complete block validator. Future sequence-lock rules can use
the same gate with `TxContext.height` as their height projection.

### `BtcLean.Consensus.Activation.LockTime`

`TxBody.lockTimeRule` packages the existing absolute-finality specification
and checker over `(TxContext, TxBody)`. It preserves the explicitly selected
clock and the transaction's final-sequence override.

Checked claims:

- `TxBody.isLockTimeSatisfied_iff`: the adapter retains the existing theorem
  deciding exactly the `LockTimeSatisfied` requirement.

Why it matters: the height gate already applies to a real contextual rule.
The adapter does not authenticate the supplied clocks or choose a network's
activation history.

### `BtcLean.Consensus.Activation.Finality`

The finality bundle always enforces block-time finality and adds MTP finality
at a supplied height. It demonstrates cumulative refinement using real rules.

Checked claims:

- `TxBody.lockTimeSatisfied_blockTime_of_medianTimePast`: MTP finality implies
  block-time finality when the supplied clocks are ordered.
- `TxBody.finalityRules_check_before`: before activation the checker is the
  existing block-time checker.
- `TxBody.finalityRules_check_of_le`: after activation it is the MTP checker,
  assuming MTP is no later than block time.

Why it matters: stronger rules can subsume older checks with explicit
hypotheses; arbitrary `TxContext` values do not establish clock order.

### `BtcLean.Consensus.Activation.ScriptFlags`

`ScriptFlagParams.blockScriptFlags` is Bitcoin Core v28.0's
`GetBlockScriptFlags` (`validation.cpp:2361-2400`): the consensus script
flags a block's inputs are checked under. A block starts from P2SH, WITNESS
and TAPROOT, or from its entry in the exception map if its hash has one, and
then gains DERSIG, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY and NULLDUMMY at
the BIP66, BIP65, CSV and segwit heights. In v28.0 those four are buried
deployments, decided by the block's own height
(`deploymentstatus.h:27-31`), so the function takes a height and a hash and
nothing from the previous block index. `ScriptFlagParams.mainnet` holds
`CMainParams`' heights (363,725, 388,381, 419,328 and 481,824) and its two
exceptions: the BIP16 exception block under no flag, and the Taproot
exception block under P2SH and WITNESS.

Checked claims:

- `ScriptFlagParams.blockScriptFlags_of_lookup_eq_none` and
  `ScriptFlagParams.blockScriptFlags_of_lookup_eq_some`: outside the
  exceptions a block has its height's flags; an exception entry replaces the
  starting flags, and the deployment flags are still added.
- `ScriptFlagParams.heightFlags_p2sh`, `ScriptFlagParams.heightFlags_witness`
  and `ScriptFlagParams.heightFlags_taproot`: outside the exceptions those
  three flags are on at every height.
- `ScriptFlagParams.blockScriptFlags_mono` and
  `ScriptFlagParams.heightFlags_mono`: for a fixed hash, a later height has at
  least the flags of an earlier one.
- `ScriptFlagParams.mainnet_blockScriptFlags_of_ne` and the five interval
  theorems from `ScriptFlagParams.mainnet_heightFlags_of_lt_derSig` to
  `ScriptFlagParams.mainnet_heightFlags_of_segwit_le`: on mainnet, a hash
  other than the two exceptions has exactly P2SH, WITNESS and TAPROOT below
  363,725, adds DERSIG from there, CHECKLOCKTIMEVERIFY from 388,381,
  CHECKSEQUENCEVERIFY from 419,328, and NULLDUMMY from 481,824.
- `ScriptFlagParams.mainnet_blockScriptFlags_bip16Exception` and
  `ScriptFlagParams.mainnet_blockScriptFlags_taprootException`: the BIP16
  exception hash gets no flag below 363,725, and the Taproot exception hash
  gets every consensus flag but TAPROOT from 481,824.

`Tests/BlockScriptFlags.lean` checks the exception hashes against Core's
display hex, the flags of each exception block at its height (170,060 and
692,261, read from two block explorers and not authenticated), and agreement
with the flag table `Tests/ScriptSpend/mainnet_spends.py` used to carry, at
16 of 16 heights. That script now takes its flags from this definition.

Why it matters: the script rule `scriptCheck` takes a flag set, and this is
the function that names which set a mainnet block uses, so a block-level
script judgment can be stated from a block's height and hash;
`connectBlockScriptsRule` in `Script/Spend/Block.lean` does so, with the coins
each transaction spends as an input
([the block script rule](../../Script/README.md#the-script-rule-of-a-block)).
Not done here: a link to btcd's `checkBlockScripts`, version-bits deployment
state, and testnet or signet parameters.
