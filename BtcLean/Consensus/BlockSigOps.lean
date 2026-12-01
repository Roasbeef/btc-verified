import BtcLean.Consensus.Rule
import BtcLean.Consensus.Limits
import BtcLean.Chainstate.Coin
import BtcLean.Transaction.Tx

/-!
  # The block signature-operation limit

  Bitcoin Core bounds the signature operations a block may contain at two
  points (Bitcoin Core v28.0, `src/validation.cpp`):

  * `CheckBlock` (`:4049-4056`), before any chain state is consulted: the
    sum of every transaction's legacy count (`GetLegacySigOpCount`), times
    `WITNESS_SCALE_FACTOR`, must not exceed `MAX_BLOCK_SIGOPS_COST`;
  * `ConnectBlock` (`:2649-2657`), with the coins each transaction spends:
    the running sum of the transactions' `GetTransactionSigOpCost` must not
    exceed `MAX_BLOCK_SIGOPS_COST` after any transaction
    (`bad-blk-sigops`).

  Both are block-wide conditions, stated here as `Rule`s over their inputs.
  As with `ScriptCheck`, the per-transaction measure is a parameter: the
  rules take any `SigOpCost` (and legacy count); `Script/SigOps` supplies
  Core's (`Tx.sigOpCost`, `Tx.legacySigOpCount`) and proves the
  `ConnectBlock` rule implies the `CheckBlock` rule for it. The spent coins
  of each transaction are an input: inside a block they include outputs of
  earlier transactions of the same block, which the block fold (#37)
  determines. That fold is where these rules attach; nothing here changes an
  existing rule.

  Core checks the running sum after each transaction; since every cost is a
  natural number, the running check passes exactly when the final sum is
  within the limit (`runningSigOpCostWithinLimit_iff`), which is the
  requirement stated here.

  Checked claims:
  * `runningSigOpCostWithinLimit_iff`: Core's running check from a total
    within the limit passes exactly when the total plus the remaining costs
    is within the limit.
  * `blockSigOpCostRule_check_eq_running`: the rule's checker is Core's
    running check from 0.
  * `blockSigOpCostRule_check_eq_false`: a block whose summed cost exceeds
    80,000 is rejected.
  * `legacySigOpCountRule_check_eq_false`: a block whose summed legacy count
    times 4 exceeds 80,000 is rejected.
-/

namespace BtcLean

/-- A transaction's signature-operation cost, given the coins it spends in
input order. -/
abbrev SigOpCost := List Coin → Tx → Nat

namespace Consensus

/-- The summed cost of a block's transactions, each with its spent coins. -/
def blockSigOpCost (cost : SigOpCost) (spentCoins : List (List Coin)) (txs : List Tx) : Nat :=
  (List.zipWith cost spentCoins txs).sum

/-- The `ConnectBlock` limit: the summed cost is at most
`maxBlockSigOpsCost`. -/
def BlockSigOpCostWithinLimit (cost : SigOpCost) (spentCoins : List (List Coin))
    (txs : List Tx) : Prop :=
  blockSigOpCost cost spentCoins txs ≤ maxBlockSigOpsCost

/-- Decides `BlockSigOpCostWithinLimit` by comparing numbers. -/
instance instDecidableBlockSigOpCostWithinLimit (cost : SigOpCost)
    (spentCoins : List (List Coin)) (txs : List Tx) :
    Decidable (BlockSigOpCostWithinLimit cost spentCoins txs) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Core's loop (`validation.cpp:2653-2657`): add each cost to the running
total and fail as soon as it exceeds `maxBlockSigOpsCost`. -/
def runningSigOpCostWithinLimit (total : Nat) : List Nat → Bool
  | [] => true
  | cost :: costs =>
    decide (total + cost ≤ maxBlockSigOpsCost) && runningSigOpCostWithinLimit (total + cost) costs

/-- From a total within the limit, Core's running check passes exactly when
the total plus the sum of the remaining costs is within the limit. -/
theorem runningSigOpCostWithinLimit_iff {total : Nat} (h : total ≤ maxBlockSigOpsCost)
    (costs : List Nat) :
    runningSigOpCostWithinLimit total costs = true ↔
      total + costs.sum ≤ maxBlockSigOpsCost := by
  induction costs generalizing total with
  | nil => simpa [runningSigOpCostWithinLimit] using h
  | cons cost costs ih =>
    simp only [runningSigOpCostWithinLimit, Bool.and_eq_true, decide_eq_true_eq,
      List.sum_cons]
    constructor
    · rintro ⟨step, rest⟩
      have := (ih step).mp rest
      omega
    · intro sum
      have step : total + cost ≤ maxBlockSigOpsCost := by omega
      exact ⟨step, (ih step).mpr (by omega)⟩

/-- The `ConnectBlock` signature-operation rule over (spent coins of each
transaction, transactions). -/
def blockSigOpCostRule (cost : SigOpCost) : Rule (List (List Coin) × List Tx) :=
  Rule.ofDecidable fun input => BlockSigOpCostWithinLimit cost input.1 input.2

/-- The rule's checker is Core's running check from 0 over the
transactions' costs. -/
theorem blockSigOpCostRule_check_eq_running (cost : SigOpCost)
    (spentCoins : List (List Coin)) (txs : List Tx) :
    (blockSigOpCostRule cost).check (spentCoins, txs) =
      runningSigOpCostWithinLimit 0 (List.zipWith cost spentCoins txs) := by
  apply Bool.eq_iff_iff.mpr
  rw [(blockSigOpCostRule cost).check_iff,
    runningSigOpCostWithinLimit_iff (Nat.zero_le _), Nat.zero_add]
  rfl

/-- A block whose summed cost exceeds 80,000 fails the rule. -/
theorem blockSigOpCostRule_check_eq_false (cost : SigOpCost) {spentCoins : List (List Coin)}
    {txs : List Tx} (h : 80_000 < blockSigOpCost cost spentCoins txs) :
    (blockSigOpCostRule cost).check (spentCoins, txs) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (blockSigOpCostRule cost).check_iff]
  change ¬ blockSigOpCost cost spentCoins txs ≤ maxBlockSigOpsCost
  unfold maxBlockSigOpsCost
  omega

/-- The `CheckBlock` limit: the summed legacy count, times
`witnessScaleFactor`, is at most `maxBlockSigOpsCost`. -/
def LegacySigOpCountWithinLimit (legacyCount : Tx → Nat) (txs : List Tx) : Prop :=
  (txs.map legacyCount).sum * witnessScaleFactor ≤ maxBlockSigOpsCost

/-- Decides `LegacySigOpCountWithinLimit` by comparing numbers. -/
instance instDecidableLegacySigOpCountWithinLimit (legacyCount : Tx → Nat) (txs : List Tx) :
    Decidable (LegacySigOpCountWithinLimit legacyCount txs) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The `CheckBlock` signature-operation rule over a block's transactions. -/
def legacySigOpCountRule (legacyCount : Tx → Nat) : Rule (List Tx) :=
  Rule.ofDecidable (LegacySigOpCountWithinLimit legacyCount)

/-- A block whose summed legacy count, times 4, exceeds 80,000 fails the
rule. -/
theorem legacySigOpCountRule_check_eq_false (legacyCount : Tx → Nat) {txs : List Tx}
    (h : 80_000 < (txs.map legacyCount).sum * 4) :
    (legacySigOpCountRule legacyCount).check txs = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (legacySigOpCountRule legacyCount).check_iff]
  change ¬ (txs.map legacyCount).sum * witnessScaleFactor ≤ maxBlockSigOpsCost
  unfold maxBlockSigOpsCost witnessScaleFactor
  omega

end Consensus

end BtcLean
