import Tests.ExtInterpreter.Vectors
import Tests.ExtInterpreter.Golden

/-!
  # The extended interpreter against layertree's artifacts

  **The opcodes exercised here are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  * Every embedded spend from layertree's transaction dump
    (`Tests/ExtInterpreter/Vectors.lean`: 23 dense depth-4 CCV0 cases, one
    per kind of transition, including layertree's negative
    `REWRITE_R_1 reclaim under assign`, plus one witness with a mutated
    Merkle-path element) gets the verdict of layertree's simulator from the
    extended rule, and every one is consistent (tapleaf hash, P2TR key).
  * The consensus rule accepts every one of them, the negatives included:
    the leaves contain `OP_SUCCESSx` bytes.
  * The transaction-level rule rejects logs that share an output the way
    two tree inputs would.
  * Every golden CCV0 depth-4 script (`spec/golden.json`) has the golden
    tapleaf hash, reads to its end under the extended pre-scan with
    layertree's table, and stops at an `OP_SUCCESSx` under BIP342's.
-/

namespace Tests.ExtInterpreter

open BtcLean BtcLean.Script BtcLean.Script.Ext

set_option linter.hashCommand false

#guard cases.length == 24
#guard cases.all fun c => c.consistent
#guard cases.all fun c => c.verdict == c.expect
#guard cases.all fun c => c.consensusVerdict
#guard cases.any fun c => !c.expect

-- The empty table gives the consensus verdict with an empty log.
#guard exit1Owner.run ExtOpcodes.none == some (.ok [])
#guard rewriteR1UnderAssign.run ExtOpcodes.none == some (.ok [])

-- The negative passes its own script and is rejected by the amount rule:
-- it assigns its 80,000 residual to an output of 60,000.
#guard rewriteR1UnderAssign.run ExtOpcodes.layertree ==
  some (.ok [⟨.checkInput, 0, 0⟩, ⟨.default, 0, 80000⟩])
#guard rewriteR1Reclaim.run ExtOpcodes.layertree ==
  some (.ok [⟨.checkInput, 0, 0⟩, ⟨.deduct, 0, 60000⟩])

-- The mutated path element changes the folded old root: the input check fails.
#guard exit1OwnerMutated.run ExtOpcodes.layertree == some (.error .ccvMismatch)

/-- The outputs of `rewriteR1Reclaim`. -/
def reclaimOutputs : List TxOut :=
  ((rewriteR1Reclaim.context.map fun ctx => ctx.tx.body.outputs.val)).getD []

-- Two inputs that each deduct output 0 (BIP 443: at most one deduct per output).
#guard ccvTxOk reclaimOutputs [[⟨.deduct, 0, 60000⟩], [⟨.deduct, 0, 60000⟩]] == false
-- A default and a deduct check of the same output, from two inputs, fail in either order.
#guard ccvTxOk reclaimOutputs [[⟨.deduct, 0, 60000⟩], [⟨.default, 0, 0⟩]] == false
#guard ccvTxOk reclaimOutputs [[⟨.default, 0, 0⟩], [⟨.deduct, 0, 60000⟩]] == false
-- Two inputs may aggregate default residuals into one output up to its amount.
#guard ccvTxOk reclaimOutputs [[⟨.default, 0, 30000⟩], [⟨.default, 0, 30000⟩]]
#guard ccvTxOk reclaimOutputs [[⟨.default, 0, 30000⟩], [⟨.default, 0, 30001⟩]] == false
-- A check of an output that does not exist fails.
#guard ccvTxOk reclaimOutputs [[⟨.default, 2, 0⟩]] == false
#guard ccvTxOk reclaimOutputs [[⟨.ignore, 7, 0⟩]]

#guard goldenScripts.length == 23
#guard goldenScripts.all fun (_, script, leaf) =>
  (tapleafHash tapscriptLeafVersion (XCase.bytes script)).bytes == XCase.bytes leaf
#guard goldenScripts.all fun (_, script, _) =>
  xscan ExtOpcodes.layertree (XCase.bytes script) == .exhausted
#guard goldenScripts.all fun (_, script, _) =>
  OpSuccessScan.scan (XCase.bytes script) == .found

end Tests.ExtInterpreter
