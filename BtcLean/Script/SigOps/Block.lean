import BtcLean.Script.SigOps.Transaction
import BtcLean.Consensus.BlockSigOps

/-!
  # Core's signature-operation measures in the block rules

  The block rules of `Consensus/BlockSigOps.lean` take the per-transaction
  measures as parameters. Here they are Core's: `Tx.sigOpCost flags`
  (`GetTransactionSigOpCost`) for the `ConnectBlock` rule and
  `Tx.legacySigOpCount` (`GetLegacySigOpCount`) for the `CheckBlock` rule.

  Every transaction costs at least four times its legacy count, so a block
  that passes the `ConnectBlock` rule also passes the `CheckBlock` rule; and
  before P2SH and SegWit the two rules coincide.

  Checked claims:
  * `blockSigOpCost_of_flags`: with P2SH and WITNESS off, a block's summed
    cost is four times its summed legacy count.
  * `legacySigOpCountRule_holds_of_blockSigOpCostRule`: a block (with one
    coin list per transaction) that passes the `ConnectBlock` rule passes the
    `CheckBlock` rule.
-/

namespace BtcLean.Script

open Consensus

/-- Core's per-transaction cost under the given flags, as the block rule's
parameter. -/
def coreSigOpCost (flags : Flags) : SigOpCost := fun coins tx => tx.sigOpCost flags coins

private theorem zipWith_sum_ge (flags : Flags) :
    ∀ (spentCoins : List (List Coin)) (txs : List Tx), spentCoins.length = txs.length →
      4 * (txs.map Tx.legacySigOpCount).sum ≤ blockSigOpCost (coreSigOpCost flags) spentCoins txs
  | [], [], _ => by simp [blockSigOpCost]
  | coins :: spentCoins, tx :: txs, h => by
    have rest := zipWith_sum_ge flags spentCoins txs (by simpa using h)
    have one := legacy_le_sigOpCost flags coins tx
    unfold blockSigOpCost at rest ⊢
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    unfold coreSigOpCost at rest ⊢
    omega

/-- With the P2SH and WITNESS flags off, a block's summed cost (one coin list
per transaction) is four times its summed legacy count. -/
theorem blockSigOpCost_of_flags {flags : Flags} (hp : flags.p2sh = false)
    (hw : flags.witness = false) :
    ∀ (spentCoins : List (List Coin)) (txs : List Tx), spentCoins.length = txs.length →
      blockSigOpCost (coreSigOpCost flags) spentCoins txs =
        4 * (txs.map Tx.legacySigOpCount).sum
  | [], [], _ => by simp [blockSigOpCost]
  | coins :: spentCoins, tx :: txs, h => by
    have rest := blockSigOpCost_of_flags hp hw spentCoins txs (by simpa using h)
    unfold blockSigOpCost at rest ⊢
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, rest, coreSigOpCost,
      sigOpCost_of_flags hp hw]
    omega

/-- A block, with one coin list per transaction, that passes the
`ConnectBlock` signature-operation rule under any flags passes the
`CheckBlock` rule. -/
theorem legacySigOpCountRule_holds_of_blockSigOpCostRule (flags : Flags)
    {spentCoins : List (List Coin)} {txs : List Tx} (hlen : spentCoins.length = txs.length)
    (h : (blockSigOpCostRule (coreSigOpCost flags)).Holds (spentCoins, txs)) :
    (legacySigOpCountRule Tx.legacySigOpCount).Holds txs := by
  have ge := zipWith_sum_ge flags spentCoins txs hlen
  change blockSigOpCost (coreSigOpCost flags) spentCoins txs ≤ maxBlockSigOpsCost at h
  change (txs.map Tx.legacySigOpCount).sum * witnessScaleFactor ≤ maxBlockSigOpsCost
  unfold witnessScaleFactor
  omega

end BtcLean.Script
