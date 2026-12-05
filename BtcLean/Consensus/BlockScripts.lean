import BtcLean.Consensus.Rule
import BtcLean.Consensus.ScriptCheck
import BtcLean.Consensus.CoinbaseStateless
import Mathlib.Data.List.Forall2

/-!
  # The script rule of a block

  Bitcoin Core v28.0's `ConnectBlock` (`src/validation.cpp`) computes the
  block's script flags once (`:2588`, `GetBlockScriptFlags`) and then, for
  every transaction that is not a coinbase (`:2659`, `!tx.IsCoinBase()`),
  runs `CheckInputScripts` (`:2664`), which checks every input of the
  transaction against the output of the coin it spends (`:2172-2181`).
  Core runs these checks when `fScriptChecks` is set; skipping them below
  an assumed-valid block is an optimisation, not a different rule, so the
  requirement here is the checked one.
  This module states that loop as a `Rule`, with the script judgment as a
  parameter (`ScriptCheck`), as `Consensus/BlockSigOps.lean` does for the
  signature-operation limit. `Script/Spend/Block.lean` instantiates the
  judgment with `scriptCheck` under the block's flags.

  The input is the pair (coins spent by each transaction, transactions), the
  convention of `BlockSigOps.lean`: inside a block the coins include outputs
  of earlier transactions of the same block, which the block fold (#37)
  determines. Unlike `blockSigOpCostRule`, which sums over `List.zipWith`
  and so ignores transactions without a coin list, this rule pairs the two
  lists with `List.Forall₂`: a coin list per transaction is part of the
  requirement, so a missing coin list cannot leave a transaction unchecked.

  A transaction is skipped when it has the coinbase shape `Tx.Coinbase`,
  Core's `IsCoinBase`, which is the test `ConnectBlock` itself applies. In a
  block that passed `CheckBlock` this is exactly the first transaction
  (`:4031-4036`, `bad-cb-missing`, `bad-cb-multiple`); stating the rule by shape rather
  than position keeps it identical to Core's loop without depending on that
  earlier check.

  Checked claims:
  * `inputScriptsCheck_iff`: the Bool checker over input indices accepts
    exactly when every input passes the judgment.
  * `blockScriptsRule_holds_iff`: the block rule holds exactly when there is
    one coin list per transaction and every input of every non-coinbase
    transaction passes the judgment with that transaction's coin list.
-/

namespace BtcLean.Consensus

/-- Every input of `tx` passes the script judgment `scriptOk` with the coin
list `coins` (`CheckInputScripts`). -/
def InputScriptsPass (scriptOk : ScriptCheck) (coins : List Coin) (tx : Tx) : Prop :=
  ∀ i < tx.body.inputs.val.length, scriptOk coins i tx = true

/-- Check every input index of `tx` with the script judgment `scriptOk` and
the coin list `coins`. -/
def inputScriptsCheck (scriptOk : ScriptCheck) (coins : List Coin) (tx : Tx) : Bool :=
  (List.range tx.body.inputs.val.length).all fun i => scriptOk coins i tx

/-- The checker accepts a transaction exactly when every input passes the
script judgment with the given coin list. -/
theorem inputScriptsCheck_iff {scriptOk : ScriptCheck} {coins : List Coin} {tx : Tx} :
    inputScriptsCheck scriptOk coins tx = true ↔ InputScriptsPass scriptOk coins tx := by
  simp [inputScriptsCheck, InputScriptsPass]

/-- Decides `InputScriptsPass` with `inputScriptsCheck`. -/
instance instDecidableInputScriptsPass (scriptOk : ScriptCheck) (coins : List Coin) :
    DecidablePred (InputScriptsPass scriptOk coins) :=
  fun _ => decidable_of_iff _ inputScriptsCheck_iff

/-- The script requirement of `ConnectBlock`: there is one coin list per
transaction, and every transaction that is not a coinbase passes
`InputScriptsPass` with its coin list. -/
def BlockScriptsPass (scriptOk : ScriptCheck) (spentCoins : List (List Coin)) (txs : List Tx) :
    Prop :=
  List.Forall₂ (fun coins tx => ¬ tx.Coinbase → InputScriptsPass scriptOk coins tx) spentCoins txs

/-- Decides `BlockScriptsPass` transaction by transaction. -/
instance instDecidableBlockScriptsPass (scriptOk : ScriptCheck) (spentCoins : List (List Coin))
    (txs : List Tx) : Decidable (BlockScriptsPass scriptOk spentCoins txs) :=
  inferInstanceAs (Decidable (List.Forall₂ _ _ _))

/-- The `ConnectBlock` script rule over (coins spent by each transaction,
transactions). -/
def blockScriptsRule (scriptOk : ScriptCheck) : Rule (List (List Coin) × List Tx) :=
  Rule.ofDecidable fun input => BlockScriptsPass scriptOk input.1 input.2

/-- The block script rule holds exactly when the coin lists and the
transactions have the same length and, for every transaction paired with its
coin list that is not a coinbase, every input index passes the judgment. -/
theorem blockScriptsRule_holds_iff (scriptOk : ScriptCheck) (spentCoins : List (List Coin))
    (txs : List Tx) :
    (blockScriptsRule scriptOk).Holds (spentCoins, txs) ↔
      spentCoins.length = txs.length ∧
        ∀ coins tx, (coins, tx) ∈ spentCoins.zip txs → ¬ tx.Coinbase →
          ∀ i < tx.body.inputs.val.length, scriptOk coins i tx = true := by
  change BlockScriptsPass scriptOk spentCoins txs ↔ _
  unfold BlockScriptsPass InputScriptsPass
  rw [List.forall₂_iff_zip]

end BtcLean.Consensus
