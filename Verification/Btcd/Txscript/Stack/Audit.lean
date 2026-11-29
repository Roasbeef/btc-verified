import Txscript.Stack.Depth
import Txscript.Stack.Peek
import Txscript.Stack.Nip
import Txscript.Stack.Pop
import Txscript.Stack.PeekValue
import Txscript.Stack.Push
import Txscript.Stack.Rearrange
import Txscript.Stack.Loops
import Lean

/-!
  # Axiom audit for the data-stack triples

  Checks the transitive axiom dependencies of every `stack` method triple
  against the repository's allowlist: `propext`, `Classical.choice`,
  `Quot.sound`. Perennial's Go semantics and the one added slice rule,
  `SliceInt32Semantics`, are typeclass parameters of each theorem, never
  axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.wpDepth, ``Perennial.wpPeekByteArray,
      ``Perennial.wpInternalNipN, ``Perennial.wpPopByteArray, ``Perennial.wpNipN,
      ``Perennial.wpPopBool, ``Perennial.wpPopInt, ``Perennial.wpPeekBool,
      ``Perennial.wpPeekInt, ``Perennial.wpFromBool, ``Perennial.wpPushBool,
      ``Perennial.wpBytes, ``Perennial.wpPtrBytes, ``Perennial.wpPushInt,
      ``Perennial.wpPickN, ``Perennial.wpRollN, ``Perennial.wpTuck,
      ``Perennial.wpDropN, ``Perennial.wpDupN, ``Perennial.wpOverN,
      ``Perennial.wpSwapN, ``Perennial.wpRotN, ``Perennial.ownStack_eraseIdx] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
