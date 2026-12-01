import BtcLean.Script.SigOps.Witness
import BtcLean.Consensus.CoinbaseStateless
import BtcLean.Consensus.Limits
import BtcLean.Chainstate.Coin

/-!
  # The signature-operation cost of a transaction

  Bitcoin Core v28.0, `src/consensus/tx_verify.cpp`:

  * `GetLegacySigOpCount` (`:111-123`): the inaccurate count of every
    scriptSig and every scriptPubKey of the transaction itself;
  * `GetP2SHSigOpCount` (`:125-140`): 0 for a coinbase; otherwise, for each
    input whose spent scriptPubKey is P2SH, the redeem script's accurate
    count (`payToScriptHashSigOpCount`);
  * `GetTransactionSigOpCost` (`:142-162`): the legacy count times
    `WITNESS_SCALE_FACTOR`; for a coinbase nothing more; otherwise, when the
    P2SH flag is set, the P2SH count times the factor, and in any case each
    input's `CountWitnessSigOps`, which is 0 unless the WITNESS flag is set.

  Spent outputs are given as the coins in input order, the convention of
  `scriptCheck`. Core asserts that every input's coin exists
  (`AccessCoin`, `assert(!coin.IsSpent())`); an input with no coin at its
  index contributes 0 here. A coinbase is `Tx.Coinbase` (one input with the
  null prevout), Core's `CTransaction::IsCoinBase`.

  Counts here are natural numbers; Core accumulates legacy and P2SH counts in
  `unsigned int`. A script counts at most 20 per byte
  (`sigOpCount_le_length`), so within the block weight limit Core's sums stay
  far below `2 ^ 32` and the two agree; that bound is not restated here.

  `inputSigOpCost` groups the per-input terms: the P2SH term times the factor
  plus the witness term. `sigOpCost_eq_inputs` proves the transaction cost is
  the legacy term plus their sum, so facts about one input's spend carry over
  to the transaction.

  Checked claims:
  * `sigOpCost_eq_inputs`: for a non-coinbase transaction the cost is
    `4 * legacy` plus the sum of the inputs' `inputSigOpCost`.
  * `sigOpCost_of_coinbase`: a coinbase costs `4 * legacy`.
  * `sigOpCost_of_flags`: with P2SH and WITNESS off every transaction costs
    `4 * legacy`.
  * `legacy_le_sigOpCost`: every transaction costs at least `4 * legacy`.
  * `inputSigOpCost_payToWitnessKeyHash`, `inputSigOpCost_payToWitnessScriptHash`,
    `inputSigOpCost_taproot`: under WITNESS a P2WPKH input costs 1, a P2WSH
    input costs the accurate count of its witness script, a taproot input
    costs 0.
-/

namespace BtcLean.Script

/-- `GetLegacySigOpCount` (`tx_verify.cpp:111-123`): the inaccurate counts of
the transaction's scriptSigs and scriptPubKeys. -/
def _root_.BtcLean.Tx.legacySigOpCount (tx : Tx) : Nat :=
  (tx.body.inputs.val.map fun input => sigOpCount false input.scriptSig.code.val).sum +
    (tx.body.outputs.val.map fun output => sigOpCount false output.scriptPubKey.code.val).sum

/-- Sum a per-input quantity over the inputs, each with its scriptSig, the
coin at its index and its witness (bottom element first); an input with no
coin contributes 0. -/
def _root_.BtcLean.Tx.sumOverInputs (f : List UInt8 → Coin → List (List UInt8) → Nat)
    (coins : List Coin) (tx : Tx) : Nat :=
  ((List.range tx.body.inputs.val.length).map fun i =>
    match tx.body.inputs.val[i]?, coins[i]? with
    | some input, some coin => f input.scriptSig.code.val coin (tx.inputWitness i)
    | _, _ => 0).sum

/-- The loop body of `GetP2SHSigOpCount` (`tx_verify.cpp:133-137`): the
redeem script's count when the spent scriptPubKey is P2SH, else 0. -/
def inputPayToScriptHashSigOps (scriptSig : List UInt8) (coin : Coin) : Nat :=
  let scriptPubKey := coin.output.scriptPubKey.code.val
  if isPayToScriptHash scriptPubKey then payToScriptHashSigOpCount scriptPubKey scriptSig else 0

/-- `GetP2SHSigOpCount` (`tx_verify.cpp:125-140`). -/
def _root_.BtcLean.Tx.payToScriptHashSigOpCount (coins : List Coin) (tx : Tx) : Nat :=
  if tx.Coinbase then 0
  else tx.sumOverInputs (fun scriptSig coin _ => inputPayToScriptHashSigOps scriptSig coin) coins

/-- The sum of the inputs' `CountWitnessSigOps` (`tx_verify.cpp:155-161`). -/
def _root_.BtcLean.Tx.witnessSigOpCount (flags : Flags) (coins : List Coin) (tx : Tx) : Nat :=
  tx.sumOverInputs (fun scriptSig coin witness =>
    countWitnessSigOps flags scriptSig coin.output.scriptPubKey.code.val witness) coins

/-- `GetTransactionSigOpCost` (`tx_verify.cpp:142-162`) under the given
consensus flags, with the spent coins in input order. -/
def _root_.BtcLean.Tx.sigOpCost (flags : Flags) (coins : List Coin) (tx : Tx) : Nat :=
  tx.legacySigOpCount * Consensus.witnessScaleFactor +
    if tx.Coinbase then 0
    else (if flags.p2sh then tx.payToScriptHashSigOpCount coins * Consensus.witnessScaleFactor
      else 0) + tx.witnessSigOpCount flags coins

/-- What one input of a non-coinbase transaction adds to its cost beyond the
legacy count: its P2SH count times the factor when P2SH is on, plus its
witness count. -/
def inputSigOpCost (flags : Flags) (scriptSig : List UInt8) (coin : Coin)
    (witness : List (List UInt8)) : Nat :=
  (if flags.p2sh then inputPayToScriptHashSigOps scriptSig coin * Consensus.witnessScaleFactor
    else 0) + countWitnessSigOps flags scriptSig coin.output.scriptPubKey.code.val witness

private theorem sumOverInputs_add (f g : List UInt8 → Coin → List (List UInt8) → Nat)
    (coins : List Coin) (tx : Tx) :
    tx.sumOverInputs (fun s c w => f s c w + g s c w) coins =
      tx.sumOverInputs f coins + tx.sumOverInputs g coins := by
  unfold Tx.sumOverInputs
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  split <;> simp

private theorem sumOverInputs_mul (k : Nat) (f : List UInt8 → Coin → List (List UInt8) → Nat)
    (coins : List Coin) (tx : Tx) :
    tx.sumOverInputs (fun s c w => f s c w * k) coins = tx.sumOverInputs f coins * k := by
  unfold Tx.sumOverInputs
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro i _
  split <;> simp

private theorem sumOverInputs_zero (coins : List Coin) (tx : Tx) :
    tx.sumOverInputs (fun _ _ _ => 0) coins = 0 := by
  unfold Tx.sumOverInputs
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  split <;> rfl

/-- A non-coinbase transaction costs four times its legacy count plus, over
its inputs, each input's P2SH count times four (when P2SH is on) and its
witness count. -/
theorem sigOpCost_eq_inputs (flags : Flags) (coins : List Coin) {tx : Tx} (h : ¬ tx.Coinbase) :
    tx.sigOpCost flags coins =
      tx.legacySigOpCount * Consensus.witnessScaleFactor +
        tx.sumOverInputs (inputSigOpCost flags) coins := by
  unfold Tx.sigOpCost inputSigOpCost Tx.witnessSigOpCount Tx.payToScriptHashSigOpCount
  simp only [h, ↓reduceIte]
  rw [sumOverInputs_add]
  congr 2
  cases flags.p2sh
  · simp [sumOverInputs_zero]
  · simp [sumOverInputs_mul]

/-- A coinbase costs four times its legacy count. -/
theorem sigOpCost_of_coinbase (flags : Flags) (coins : List Coin) {tx : Tx} (h : tx.Coinbase) :
    tx.sigOpCost flags coins = 4 * tx.legacySigOpCount := by
  simp [Tx.sigOpCost, h, Consensus.witnessScaleFactor, Nat.mul_comm]

/-- With the P2SH and WITNESS flags off every transaction costs four times
its legacy count. -/
theorem sigOpCost_of_flags {flags : Flags} (hp : flags.p2sh = false) (hw : flags.witness = false)
    (coins : List Coin) (tx : Tx) : tx.sigOpCost flags coins = 4 * tx.legacySigOpCount := by
  have hzero : tx.witnessSigOpCount flags coins = 0 := by
    unfold Tx.witnessSigOpCount
    simp only [countWitnessSigOps_of_witness_false hw]
    exact sumOverInputs_zero coins tx
  simp [Tx.sigOpCost, hp, hzero, Consensus.witnessScaleFactor, Nat.mul_comm]

/-- Every transaction costs at least four times its legacy count. -/
theorem legacy_le_sigOpCost (flags : Flags) (coins : List Coin) (tx : Tx) :
    4 * tx.legacySigOpCount ≤ tx.sigOpCost flags coins := by
  unfold Tx.sigOpCost Consensus.witnessScaleFactor
  omega

/-- Under WITNESS an input spending a P2WPKH output `OP_0 <20 bytes>` costs 1,
whatever its scriptSig and witness. -/
theorem inputSigOpCost_payToWitnessKeyHash {flags : Flags} (hw : flags.witness = true)
    {coin : Coin} {hash : List UInt8}
    (hspk : coin.output.scriptPubKey.code.val = 0x00 :: 0x14 :: hash) (hlen : hash.length = 20)
    (scriptSig : List UInt8) (witness : List (List UInt8)) :
    inputSigOpCost flags scriptSig coin witness = 1 := by
  have notP2sh : isPayToScriptHash (0x00 :: 0x14 :: hash) = false := by
    simp [isPayToScriptHash]
  simp [inputSigOpCost, inputPayToScriptHashSigOps, hspk, notP2sh,
    countWitnessSigOps_payToWitnessKeyHash hw hlen]

/-- Under WITNESS an input spending a P2WSH output `OP_0 <32 bytes>` costs the
accurate count of its last witness element, whatever its scriptSig. -/
theorem inputSigOpCost_payToWitnessScriptHash {flags : Flags} (hw : flags.witness = true)
    {coin : Coin} {hash : List UInt8}
    (hspk : coin.output.scriptPubKey.code.val = 0x00 :: 0x20 :: hash) (hlen : hash.length = 32)
    (scriptSig : List UInt8) (inputs : List (List UInt8)) (witnessScript : List UInt8) :
    inputSigOpCost flags scriptSig coin (inputs ++ [witnessScript]) =
      sigOpCount true witnessScript := by
  have notP2sh : isPayToScriptHash (0x00 :: 0x20 :: hash) = false := by
    simp [isPayToScriptHash]
  simp [inputSigOpCost, inputPayToScriptHashSigOps, hspk, notP2sh,
    countWitnessSigOps_payToWitnessScriptHash hw hlen]

/-- An input spending a taproot output `OP_1 <32 bytes>` costs 0 beyond the
legacy count, under every flag set and whatever its scriptSig and witness. -/
theorem inputSigOpCost_taproot (flags : Flags) {coin : Coin} {outputKey : List UInt8}
    (hspk : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: outputKey)
    (hlen : outputKey.length = 32) (scriptSig : List UInt8) (witness : List (List UInt8)) :
    inputSigOpCost flags scriptSig coin witness = 0 := by
  have notP2sh : isPayToScriptHash (0x51 :: 0x20 :: outputKey) = false := by
    simp [isPayToScriptHash]
  simp [inputSigOpCost, inputPayToScriptHashSigOps, hspk, notP2sh,
    countWitnessSigOps_taproot flags hlen]

end BtcLean.Script
