import BtcLean.Script.Spend.ScriptCheck

/-!
  # One spend in a chain of transactions

  A lineage of a protocol coin is a list of spends: each is a transaction,
  the coins its inputs spend (in input order), and the index of the input
  spending the protocol coin. `SpendStep.context` is that input's spend
  and `SpendStep.witness` its witness.
-/

namespace LeanScript

open BtcLean BtcLean.Script

/-- A transaction spending a protocol coin at one of its inputs. -/
structure SpendStep where
  /-- The coins the transaction's inputs spend, in input order. -/
  coins : List Coin
  /-- The transaction. -/
  tx : Tx
  /-- The input spending the protocol coin. -/
  index : Nat

namespace SpendStep

/-- The spend of the protocol coin's input. -/
def context (st : SpendStep) : SpendContext := ⟨st.coins.map Coin.output, st.index, st.tx⟩

/-- The witness of the protocol coin's input. -/
def witness (st : SpendStep) : List (List UInt8) := st.tx.inputWitness st.index

end SpendStep

end LeanScript
