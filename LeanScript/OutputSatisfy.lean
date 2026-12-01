import LeanScript.OutputSpend
import Mathlib.Data.List.MinMax

/-!
  # Satisfying a Taproot output

  Given a compiled output, the spend (transaction, input index, spent
  outputs), a signing oracle and secrets, `TapOutput.satisfy` lists every
  path it can complete and returns the complete input witness of the
  cheapest by serialized size:

  * the key path, when the oracle signs the key-path signature hash
    (`SIGHASH_DEFAULT`, no annex, no extension) under the output key and the
    signature passes `checkSchnorrSignature`. The oracle must hold the
    *tweaked* secret key; `Bip340.tweakSecretKey` computes it (an unproved
    transcription, like the signer; nothing proved depends on it, since the
    satisfier checks the signature itself);
  * each leaf whose own satisfier succeeds, as its stack items, its script
    and its generated control block.

  The satisfier never adds an annex.

  Checked claims:
  * `annex?_eq_none_of_getLast`: a witness whose last element does not
    start with `0x50` has no annex.
  * `satisfy_sound`: every witness the satisfier returns is accepted by
    `verifyTaprootWith exec`, given each leaf's flag precondition; and by
    `verifyScript` on the compiled scriptPubKey for the stock rule
    (`verifyScript_of_satisfy`).
  * `satisfy_complete`: the satisfier returns a witness whenever the oracle
    signs the key path validly or some leaf is satisfiable.
  * `satisfy_cheapest`: the returned witness is no larger than any other
    candidate.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Taproot

namespace TapOutput

variable {exec : LeafExec}

/-- The key-path signature hash of a spend: `SIGHASH_DEFAULT`, no annex, no
script-path extension. -/
def keyPathSighash (ctx : SpendContext) : Option Hash256 :=
  Sighash.taproot ctx.spentOutputs ctx.tx ctx.index 0 none none

/-- The key-path witness: the oracle's signature on the key-path signature
hash under the output key, when the spend's checker accepts it. -/
def keyPathWitness (ctx : SpendContext) (outputKey : List UInt8) (signer : Signer) :
    Option (List (List UInt8)) := do
  let h ← keyPathSighash ctx
  let sig ← signer outputKey h.bytes
  match ctx.checkSchnorrSignature none none sig outputKey with
  | .ok () => some [sig]
  | .error _ => none

/-- The script-path witnesses the leaves' satisfiers complete: stack items
(bottom first), the leaf script, the leaf's control block. -/
def leafWitnesses (d : TapOutput exec) (odd : Bool) (ctx : SpendContext) (signer : Signer)
    (secrets : List (List UInt8)) : List (List (List UInt8)) :=
  (d.controls odd).filterMap fun p =>
    (p.1.satisfy ctx signer secrets).map fun stack => stack.reverse ++ [p.1.script, p.2]

/-- Every complete witness the satisfier can build for a compiled output. -/
def candidates (d : TapOutput exec) (odd : Bool) (outputKey : List UInt8) (ctx : SpendContext)
    (signer : Signer) (secrets : List (List UInt8)) : List (List (List UInt8)) :=
  (keyPathWitness ctx outputKey signer).toList ++ leafWitnesses d odd ctx signer secrets

/-- The output-level satisfier: the cheapest complete witness (by serialized
size) for spending the compiled output, if any path can be completed. -/
def satisfy (d : TapOutput exec) (ctx : SpendContext) (signer : Signer)
    (secrets : List (List UInt8)) : Option (List (List UInt8)) :=
  match d.compile with
  | none => none
  | some (odd, q) => (candidates d odd q ctx signer secrets).argmin witnessSerializedSize

/-- A witness whose last element does not start with the annex tag has no
annex. -/
theorem annex?_eq_none_of_getLast {witness : List (List UInt8)} {last : List UInt8}
    (h : witness.getLast? = some last) (hne : last.head? ≠ some annexTag) :
    annex? witness = none := by
  cases ha : annex? witness with
  | none => rfl
  | some a =>
    obtain ⟨-, hl, hh⟩ := (annex?_eq_some_iff witness a).mp ha
    rw [h, Option.some.injEq] at hl
    subst hl
    exact absurd hh hne

private theorem weightOf_le_of_append {stack : List (List UInt8)} {s c : List UInt8} :
    (weightOf stack : Int) ≤ witnessSerializedSize (stack.reverse ++ [s, c]) + 50 := by
  have h₁ := weightOf_le_witnessSerializedSize (stack.reverse ++ [s, c])
  have h₂ : weightOf stack ≤ weightOf (stack.reverse ++ [s, c]) := by
    rw [weightOf_append, weightOf_reverse]; omega
  omega

/-- **Soundness of the satisfier.** If every leaf's flag precondition holds,
every witness the satisfier returns for a compiled output is accepted by
`verifyTaprootWith exec` under the output key. -/
theorem satisfy_sound {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {ctx : SpendContext} {signer : Signer} {secrets : List (List UInt8)}
    {witness : List (List UInt8)} (h : d.satisfy ctx signer secrets = some witness) :
    verifyTaprootWith exec flags ctx witness q = .ok () := by
  simp only [satisfy, hc] at h
  have hmem := List.argmin_mem h
  simp only [candidates, List.mem_append, Option.mem_toList] at hmem
  rcases hmem with hk | hl
  · simp only [keyPathWitness, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
    obtain ⟨hh, -, sig, -, hk⟩ := hk
    split at hk
    · rename_i hok
      cases hk
      exact accepted_of_keyPath flags ⟨sig, by simp [stripAnnex, annex?], hok⟩
    · cases hk
  · simp only [leafWitnesses, List.mem_filterMap, Option.map_eq_some_iff] at hl
    obtain ⟨⟨leaf, control⟩, hm, stack, hs, rfl⟩ := hl
    obtain ⟨path, hp, hparse⟩ := parse_of_mem_controls hc hm
    obtain ⟨path', -, hctl⟩ := mem_controls_iff.mp hm
    have hannex : annex? (stack.reverse ++ [leaf.script, control]) = none :=
      annex?_eq_none_of_getLast (last := control) (by simp)
        (by rw [hctl]; exact controlBlock_head_ne_annexTag leaf.validVersion _ _ _)
    simp only
    refine (verifyTaprootWith_eq_ok_iff exec flags ctx _ q).mpr (.inr ⟨_, leaf.script, stack, _,
      by simp [stripAnnex, hannex], hparse, verifyScriptPath_of_mem_controls hc hm, ?_⟩)
    rw [hannex]
    exact leaf.satisfy_sound (hpre leaf (mem_leaves_of_mem_paths hp)) hs weightOf_le_of_append

/-- **Soundness through `verifyScript`.** With WITNESS and TAPROOT active
and every leaf's flag precondition, every witness the satisfier returns for
a compiled stock output is accepted by `verifyScript` on the compiled
scriptPubKey with an empty scriptSig. -/
theorem verifyScript_of_satisfy {d : TapOutput stockExec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {ctx : SpendContext} {signer : Signer} {secrets : List (List UInt8)}
    {witness : List (List UInt8)} (h : d.satisfy ctx signer secrets = some witness) :
    verifyScript flags ctx [] (scriptPubKey q) witness = .ok () := by
  rw [scriptPubKey, verifyScript_eq_verifyTaproot hwitness htaproot ctx
    (compile_outputKey_length hc) (compile_castToBool hc), verifyTaproot_eq_verifyTaprootWith]
  exact satisfy_sound hc hpre h

/-- **Completeness of the satisfier.** For a compiled output, if the oracle
signs the key-path signature hash under the output key with a signature the
spend's checker accepts, or some leaf of the output is satisfiable, the
satisfier returns a witness. -/
theorem satisfy_complete {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {ctx : SpendContext} {signer : Signer}
    {secrets : List (List UInt8)}
    (h : (∃ hash sig, keyPathSighash ctx = some hash ∧ signer q hash.bytes = some sig ∧
        ctx.checkSchnorrSignature none none sig q = .ok ()) ∨
      ∃ leaf ∈ d.leaves, leaf.Satisfiable ctx signer secrets) :
    (d.satisfy ctx signer secrets).isSome = true := by
  simp only [satisfy, hc]
  rw [Option.isSome_iff_ne_none, Ne, List.argmin_eq_none]
  rcases h with ⟨hash, sig, hh, hs, hok⟩ | ⟨leaf, hl, hsat⟩
  · have : keyPathWitness ctx q signer = some [sig] := by
      simp [keyPathWitness, hh, hs, hok]
    simp [candidates, this]
  · obtain ⟨stack, hstack⟩ := Option.isSome_iff_exists.mp (leaf.satisfy_complete hsat)
    have hl' : leaf ∈ d.leaves := hl
    unfold leaves at hl'
    split at hl'
    · cases hl'
    · rename_i t ht
      obtain ⟨path, hp⟩ := TapTree.exists_mem_paths_of_mem_leaves LeafSpec.key hl'
      have hm : (leaf, controlBlock leaf.version odd d.internalKey path) ∈ d.controls odd :=
        mem_controls_iff.mpr ⟨path, by simp [paths, ht, hp], rfl⟩
      intro hnil
      have : stack.reverse ++ [leaf.script, controlBlock leaf.version odd d.internalKey path] ∈
          candidates d odd q ctx signer secrets := by
        simp only [candidates, leafWitnesses, List.mem_append, List.mem_filterMap]
        exact .inr ⟨_, hm, by simp [hstack]⟩
      rw [hnil] at this
      cases this

/-- The satisfier's witness is no larger, serialized, than any candidate
witness for the output. -/
theorem satisfy_cheapest {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {ctx : SpendContext} {signer : Signer}
    {secrets : List (List UInt8)} {witness other : List (List UInt8)}
    (h : d.satisfy ctx signer secrets = some witness)
    (hother : other ∈ candidates d odd q ctx signer secrets) :
    witnessSerializedSize witness ≤ witnessSerializedSize other := by
  simp only [satisfy, hc] at h
  exact List.le_of_mem_argmin hother h

end TapOutput

end LeanScript
