import Txscript.Tokenizer.Parses
import Txscript.Tokenizer.OpSuccess
import Txscript.Tokenizer.PushOnly
import Txscript.Tokenizer.FinalData
import Txscript.Tokenizer.SigOps
import Lean

/-!
  # Axiom audit for the tokenizer triples

  Checks the transitive axiom dependencies of the tokenizer triples and their
  pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. The Go-side assumptions (the opcode and
  OP_SUCCESS tables on the heap, `SliceInt32Semantics`,
  `SliceInt32LowSemantics`, the `LittleEndian` width specs, the generated type
  layouts and function unfoldings) are hypotheses or typeclass parameters of
  each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptTokenizer.opcodeLength_cases,
      ``Perennial.TxscriptTokenizer.successOpcodeTable_eq,
      ``Perennial.TxscriptTokenizer.opcodeLength_token,
      ``Perennial.TxscriptTokenizer.read_of_opcodeLength_eq_one,
      ``Perennial.TxscriptTokenizer.read_of_one_lt_opcodeLength,
      ``Perennial.TxscriptTokenizer.read_of_opcodeLength_neg,
      ``Perennial.TxscriptTokenizer.isOpcodeTable_entry,
      ``Perennial.TxscriptTokenizer.next_of_failed,
      ``Perennial.TxscriptTokenizer.next_of_remaining_nil,
      ``Perennial.TxscriptTokenizer.next_of_cons_some,
      ``Perennial.TxscriptTokenizer.next_of_cons_none,
      ``Perennial.TxscriptTokenizer.next_cases,
      ``Perennial.TxscriptTokenizer.wpDone,
      ``Perennial.TxscriptTokenizer.wpNext,
      ``Perennial.TxscriptTokenizer.wpErr,
      ``Perennial.TxscriptTokenizer.wpOpcode,
      ``Perennial.TxscriptTokenizer.wpData,
      ``Perennial.TxscriptTokenizer.wpByteIndex,
      ``Perennial.TxscriptTokenizer.wpOpcodePosition,
      ``Perennial.TxscriptTokenizer.wpScript,
      ``Perennial.TxscriptTokenizer.wpMakeScriptTokenizer,
      ``Perennial.TxscriptTokenizer.ownTokenizer_init,
      ``Perennial.TxscriptTokenizer.wpCheckScriptParses,
      ``Perennial.TxscriptTokenizer.successTableVal_lookup,
      ``Perennial.TxscriptTokenizer.wpScriptHasOpSuccess,
      ``Perennial.TxscriptTokenizer.isPushOnly_cons,
      ``Perennial.TxscriptTokenizer.wpIsPushOnlyScript,
      ``Perennial.TxscriptTokenizer.finalDataFrom_cons,
      ``Perennial.TxscriptTokenizer.wpFinalOpcodeData,
      ``Perennial.TxscriptTokenizer.wpAsSmallInt,
      ``Perennial.TxscriptTokenizer.wpCountSigOpsV0] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
