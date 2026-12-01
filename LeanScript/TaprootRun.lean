import LeanScript.TaprootRule

/-!
  # The Taproot rule with a leaf run that sees the control block

  `verifyTaprootWith exec` (`TaprootRule.lean`) passes a revealed leaf's
  execution only the leaf version, and expects a verdict without a result.
  A rule set whose leaf scripts read the input's Taproot internal key and
  script-tree Merkle root (BIP 443's `OP_CHECKCONTRACTVERIFY`) and report
  something back to the transaction (the extension's log of checks) needs
  slightly more. `verifyTaprootRun lift run` is the same rule with

  * the leaf run (`LeafRun ε ρ`) given the parsed control block, from which
    it can read the leaf version, the internal key and the Merkle root the
    block proves (`ControlBlock.merkleRoot`), and returning `Except ε ρ`;
  * the key path and the rule's own failures (`SpendError`) mapped into the
    result type by `lift`.

  Annex removal, the key path and the commitment check are those of
  `verifyTaprootWith`. The stock rule is the instance `lift = id`,
  `run = exec.toRun` (`verifyTaprootWith_eq_verifyTaprootRun`, by `rfl`);
  the extended rule of `BtcLean.Script.Ext` is another instance
  (`XLeafSpec.lean`, `xVerifyTaproot_eq_verifyTaprootRun`).

  Checked claims:
  * `verifyTaprootWith_eq_verifyTaprootRun`: the parameterised stock rule is
    an instance.
  * `verifyTaprootRun_eq_ok_iff`: for a `lift` that succeeds only on the
    key path's success, with a fixed result, the rule returns a result
    exactly on the key path (`KeyPathAccepts`, with that result) or when the
    witness is stack items, a script and a control block that parses and
    proves the script against the program, and the run returns the result
    on the items under the control block, the annex and the witness's
    serialized size plus 50 as weight.
-/

namespace LeanScript

open BtcLean BtcLean.Script

/-- How a revealed leaf runs once its commitment checked, seeing the parsed
control block: flags, the spend, the annex, the initial validation weight,
the control block, the script and the stack items (top first), with a
result. -/
abbrev LeafRun (ε ρ : Type) :=
  Flags → SpendContext → Option (List UInt8) → Int → Taproot.ControlBlock → List UInt8 →
    List (List UInt8) → Except ε ρ

/-- A leaf execution that only reads the leaf version, as a leaf run. -/
def LeafExec.toRun (exec : LeafExec) : LeafRun SpendError Unit :=
  fun flags ctx annex weight cb script stack =>
    exec flags ctx annex weight cb.leafVersion script stack

/-- BIP341 Taproot spending of a 32-byte program with the leaf run as a
parameter, and the key path's verdict and the rule's own failures mapped by
`lift`. -/
def verifyTaprootRun {ε ρ : Type} (lift : Except SpendError Unit → Except ε ρ)
    (run : LeafRun ε ρ) (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (program : List UInt8) : Except ε ρ :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => lift (.error .witnessProgramWitnessEmpty)
  | [sig] => lift (ctx.checkSchnorrSignature annex none sig program)
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | none => lift (.error .taprootWrongControlSize)
    | some cb =>
      if !Taproot.verifyScriptPath program control script then
        lift (.error .witnessProgramMismatch)
      else run flags ctx annex (witnessSerializedSize witness + 50) cb script inputs

/-- The parameterised stock rule is `verifyTaprootRun` with the identity
lift and the execution as a run that reads the leaf version. -/
theorem verifyTaprootWith_eq_verifyTaprootRun (exec : LeafExec) (flags : Flags)
    (ctx : SpendContext) (witness : List (List UInt8)) (program : List UInt8) :
    verifyTaprootWith exec flags ctx witness program =
      verifyTaprootRun id exec.toRun flags ctx witness program := rfl

private theorem reverse_eq_cons_cons {w : List (List UInt8)} {c s : List UInt8}
    {stack : List (List UInt8)} : w.reverse = c :: s :: stack ↔ w = stack.reverse ++ [s, c] := by
  constructor
  · intro h; rw [← List.reverse_reverse w, h]; simp
  · rintro rfl; simp

/-- For a `lift` that returns a result only when the key path's verdict is
success, and then the result `r₀`, the rule returns `x` exactly on the key
path with `x = r₀`, or when after annex removal the witness is stack items
(bottom first), a script and a control block that parses and proves the
script against the program, and the run returns `x` on the items. -/
theorem verifyTaprootRun_eq_ok_iff {ε ρ : Type} {lift : Except SpendError Unit → Except ε ρ}
    {r₀ : ρ} (hlift : ∀ r x, lift r = .ok x ↔ r = .ok () ∧ x = r₀) (run : LeafRun ε ρ)
    (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8)) (program : List UInt8)
    (x : ρ) :
    verifyTaprootRun lift run flags ctx witness program = .ok x ↔
      (KeyPathAccepts ctx witness program ∧ x = r₀) ∨
      ∃ control script stack cb,
        Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
        Taproot.ControlBlock.parse control = some cb ∧
        Taproot.verifyScriptPath program control script = true ∧
        run flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50) cb script
          stack = .ok x := by
  unfold verifyTaprootRun KeyPathAccepts
  generalize hs : Taproot.stripAnnex witness = s
  match hr : s.reverse with
  | [] =>
    have : s = [] := List.reverse_eq_nil_iff.mp hr
    subst this
    simp [hlift]
  | [sig] =>
    have : s = [sig] := by rw [← List.reverse_reverse s, hr]; rfl
    subst this
    simp only [hlift, List.cons.injEq, and_true, exists_eq_left']
    constructor
    · exact .inl
    · rintro (h | ⟨control, script, stack, cb, h, -⟩)
      · exact h
      · have := congrArg List.length h; simp at this
  | control :: script :: inputs =>
    have hs' : s = inputs.reverse ++ [script, control] := reverse_eq_cons_cons.mp hr
    simp only
    have hkey : ¬ ∃ sig, s = [sig] := by
      rintro ⟨sig, h⟩; rw [hs'] at h; have := congrArg List.length h; simp at this
    have huniq : ∀ c s' st, s = st.reverse ++ [s', c] →
        c = control ∧ s' = script ∧ st = inputs := by
      intro c s' st h
      rw [hs'] at h
      have h₁ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h₁
      refine ⟨h₁.2.2.symm, h₁.2.1.symm, ?_⟩
      exact (List.reverse_inj.mp h₁.1).symm
    split
    · rename_i hp
      simp only [hlift, reduceCtorEq, false_and, false_iff, not_or, not_exists, not_and]
      refine ⟨by rintro ⟨sig, h, -⟩; exact absurd ⟨sig, h⟩ hkey, fun c s' st cb h hcb => ?_⟩
      obtain ⟨rfl, -, -⟩ := huniq _ _ _ h
      rw [hcb] at hp; cases hp
    · rename_i cb hcb
      split
      · rename_i hv
        simp only [hlift, reduceCtorEq, false_and, false_iff, not_or, not_exists, not_and]
        refine ⟨by rintro ⟨sig, h, -⟩; exact absurd ⟨sig, h⟩ hkey,
          fun c s' st cb' h _ hpath => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
        simp [hpath] at hv
      · rename_i hv
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hv
        constructor
        · intro h
          exact .inr ⟨control, script, inputs, cb, hs', hcb, by simpa using hv, h⟩
        · rintro (⟨⟨sig, h, -⟩, -⟩ | ⟨c, s', st, cb', h, hcb', -, hexec⟩)
          · exact absurd ⟨sig, h⟩ hkey
          · obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
            rw [hcb] at hcb'; cases hcb'
            exact hexec

end LeanScript
