import Txscript.FindAndDelete.Delete
import Txscript.FindAndDelete.RemoveOpcode
import Lean

/-!
  # Axiom audit for the `FindAndDelete` triples

  Checks the transitive axiom dependencies of the `findanddelete.go` triples
  and their pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. The Go-side assumptions (`bytes.Equal`'s
  contract, the opcode table, the `LittleEndian` width specs, the generated
  type layouts and function unfoldings) are
  hypotheses or typeclass parameters of each theorem, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptFindAndDelete.findAndDeleteFrom_eq_afterDrop,
      ``Perennial.TxscriptFindAndDelete.afterDrop_drop,
      ``Perennial.TxscriptFindAndDelete.opEnd_of_length_le,
      ``Perennial.TxscriptFindAndDelete.opEnd_of_gt,
      ``Perennial.TxscriptFindAndDelete.opEnd_of_direct,
      ``Perennial.TxscriptFindAndDelete.opEnd_of_pushData,
      ``Perennial.TxscriptFindAndDelete.isPrefixOf_drop_iff,
      ``Perennial.TxscriptFindAndDelete.findAndDelete_eq_self_of_length_eq,
      ``Perennial.TxscriptFindAndDelete.ofU8_pushEncoding,
      ``Perennial.TxscriptFindAndDelete.wpPushEncoding,
      ``Perennial.TxscriptFindAndDelete.sint_le2,
      ``Perennial.TxscriptFindAndDelete.sint_le4,
      ``Perennial.TxscriptFindAndDelete.wpScriptOpEnd,
      ``Perennial.TxscriptFindAndDelete.DeleteInv.remove,
      ``Perennial.TxscriptFindAndDelete.DeleteInv.keep,
      ``Perennial.TxscriptFindAndDelete.DeleteInv.finish,
      ``Perennial.TxscriptFindAndDelete.wpFindAndDelete,
      ``Perennial.TxscriptFindAndDelete.wpRemoveSignature,
      ``Perennial.TxscriptFindAndDelete.removeCodeSeparators_cons_some,
      ``Perennial.TxscriptFindAndDelete.wp_slice_append_cap,
      ``Perennial.TxscriptFindAndDelete.wpRemoveOpcodeRaw] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
