import LeanScript.Leaf

/-!
  # The Taproot rule, parameterised by leaf execution

  BIP341's spend rule for a Taproot output splits into a part that does not
  depend on how a leaf script runs — annex removal, the key path, control
  block parsing and the commitment check — and the execution of a revealed
  leaf. `verifyTaprootWith exec` is the rule with the execution as a
  parameter (`LeafExec`: given flags, the spend, the annex, the validation
  weight, the leaf version, the script and the stack items, accept or
  fail). The stock rule is `stockExec`: tapscript (`0xc0`) leaves run
  `ExecuteWitnessScript`, every other leaf version succeeds; with it
  `verifyTaprootWith` is the repository's `verifyTaproot` on the nose
  (`verifyTaproot_eq_verifyTaprootWith`). An interpreter with extra opcodes
  instantiates `exec` differently and reuses every theorem stated here and
  in the tree layer.

  Checked claims:
  * `verifyTaproot_eq_verifyTaprootWith`: the stock rule is `verifyTaproot`.
  * `verifyTaprootWith_eq_ok_iff`: the rule accepts exactly when, after the
    annex is removed, the witness is one key-path signature that
    `checkSchnorrSignature` accepts under the output key (with the annex
    and no extension), or it is stack items, a script and a control block
    that parses and proves the script against the output key, and the leaf
    execution accepts the items under the control block's leaf version,
    the annex and the witness's serialized size plus 50 as weight.
  * `verifyScript_eq_verifyTaproot` (in `BtcLean.Script.Spend.Properties`) connects
    this to `verifyScript` for an `OP_1 <32 bytes>` scriptPubKey.
-/

namespace LeanScript

open BtcLean BtcLean.Script

/-- How a revealed leaf runs once its commitment checked: flags, the spend,
the annex, the initial validation weight, the leaf version, the script and
the stack items (top first). -/
abbrev LeafExec :=
  Flags → SpendContext → Option (List UInt8) → Int → UInt8 → List UInt8 → List (List UInt8) →
    Except SpendError Unit

/-- The stock leaf execution (BIP342): a tapscript leaf runs
`ExecuteWitnessScript` under the spend's checker for that leaf; every other
leaf version succeeds. -/
def stockExec : LeafExec := fun flags ctx annex weight version script stack =>
  if version = tapscriptLeafVersion then
    executeWitnessScript flags .tapscript (ctx.signatureChecker annex
      (some (tapleafHash version script))) weight script stack
  else .ok ()

/-- BIP341 Taproot spending of a 32-byte program with the leaf execution as
a parameter: annex removal, then the key path or the script path's
commitment check followed by `exec`. -/
def verifyTaprootWith (exec : LeafExec) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) : Except SpendError Unit :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => .error .witnessProgramWitnessEmpty
  | [sig] => ctx.checkSchnorrSignature annex none sig program
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | none => .error .taprootWrongControlSize
    | some cb =>
      if !Taproot.verifyScriptPath program control script then .error .witnessProgramMismatch
      else exec flags ctx annex (witnessSerializedSize witness + 50) cb.leafVersion script inputs

/-- Whether a byte is a usable leaf version: even (the low bit of the
control byte is the output key's parity) and not `0x50`, which as the first
byte of the last witness element would make it an annex (BIP341). -/
def validLeafVersion (v : UInt8) : Bool := v &&& 0xfe == v && v != 0x50

/-- With the stock leaf execution, the parameterised rule is the
repository's `verifyTaproot`. -/
theorem verifyTaproot_eq_verifyTaprootWith (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) :
    verifyTaproot flags ctx witness program =
      verifyTaprootWith stockExec flags ctx witness program := rfl

/-- The key-path condition: after the annex is removed the witness is one
signature, and `checkSchnorrSignature` accepts it under the output key with
the witness's annex and no script-path extension. -/
def KeyPathAccepts (ctx : SpendContext) (witness : List (List UInt8)) (program : List UInt8) :
    Prop :=
  ∃ sig, Taproot.stripAnnex witness = [sig] ∧
    ctx.checkSchnorrSignature (Taproot.annex? witness) none sig program = .ok ()

private theorem reverse_eq_cons_cons {w : List (List UInt8)} {c s : List UInt8}
    {stack : List (List UInt8)} : w.reverse = c :: s :: stack ↔ w = stack.reverse ++ [s, c] := by
  constructor
  · intro h; rw [← List.reverse_reverse w, h]; simp
  · rintro rfl; simp

/-- The parameterised rule accepts exactly on the key path (`KeyPathAccepts`)
or on a script path: after the annex is removed the witness is stack items
(bottom first), a script and a control block; the control block parses and
proves the script against the program; and the leaf execution accepts the
items under its leaf version, the annex and the witness's serialized size
plus 50 as weight. -/
theorem verifyTaprootWith_eq_ok_iff (exec : LeafExec) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) :
    verifyTaprootWith exec flags ctx witness program = .ok () ↔
      KeyPathAccepts ctx witness program ∨
      ∃ control script stack cb,
        Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
        Taproot.ControlBlock.parse control = some cb ∧
        Taproot.verifyScriptPath program control script = true ∧
        exec flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50)
          cb.leafVersion script stack = .ok () := by
  unfold verifyTaprootWith KeyPathAccepts
  generalize hs : Taproot.stripAnnex witness = s
  match hr : s.reverse with
  | [] =>
    have : s = [] := List.reverse_eq_nil_iff.mp hr
    subst this
    simp
  | [sig] =>
    have : s = [sig] := by rw [← List.reverse_reverse s, hr]; rfl
    subst this
    simp only [List.cons.injEq, and_true, exists_eq_left']
    constructor
    · exact .inl
    · rintro (h | ⟨control, script, stack, cb, h, -⟩)
      · exact h
      · have := congrArg List.length h; simp at this
  | control :: script :: inputs =>
    have hs' : s = inputs.reverse ++ [script, control] := reverse_eq_cons_cons.mp hr
    simp only
    split
    · rename_i hp
      simp only [reduceCtorEq, false_iff, not_or, not_exists, not_and]
      refine ⟨fun sig h => ?_, fun c s' st cb h hcb => ?_⟩
      · rw [hs'] at h; have := congrArg List.length h; simp at this
      · rw [hs'] at h
        have := List.append_inj' h rfl
        simp only [List.cons.injEq, and_true] at this
        rw [← this.2.2] at hcb; rw [hcb] at hp; cases hp
    · rename_i cb hcb
      have huniq : ∀ c s' st, s = st.reverse ++ [s', c] →
          c = control ∧ s' = script ∧ st = inputs := by
        intro c s' st h
        rw [hs'] at h
        have h₁ := List.append_inj' h rfl
        simp only [List.cons.injEq, and_true] at h₁
        refine ⟨h₁.2.2.symm, h₁.2.1.symm, ?_⟩
        exact (List.reverse_inj.mp h₁.1).symm
      split
      · rename_i hv
        simp only [reduceCtorEq, false_iff, not_or, not_exists, not_and]
        refine ⟨fun sig h => ?_, fun c s' st cb' h _ hpath => ?_⟩
        · rw [hs'] at h; have := congrArg List.length h; simp at this
        · obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
          simp [hpath] at hv
      · rename_i hv
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hv
        constructor
        · intro h
          exact .inr ⟨control, script, inputs, cb, hs', hcb, by simpa using hv, h⟩
        · rintro (⟨sig, h, -⟩ | ⟨c, s', st, cb', h, hcb', -, hexec⟩)
          · rw [hs'] at h; have := congrArg List.length h; simp at this
          · obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ h
            rw [hcb] at hcb'; cases hcb'
            exact hexec

end LeanScript
