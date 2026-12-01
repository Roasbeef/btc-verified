import LeanScript.Branches
import LeanScript.CondLeaf
import LeanScript.InputPlan

/-!
  # Taproot outputs with named branches

  The `taproot` command (`Surface/Command.lean`) writes an output as a key
  line and a list of named branches, one tap leaf per branch. Everything it
  generates rests on the generic definitions here, proved once for any list
  of branch names:

  * `TapTree.balanced`: a balanced tree over a non-empty list of leaves,
    whose leaves are the list, in order (`leaves_balanced`);
  * `policyLeaves`: one `LeafSpec.policy` per policy, when all are well
    formed (checked by computation);
  * `TapOutput.ofBranches key f b bs`: the output with internal key `key`
    and a balanced tree of the leaves `f b`, `f c` for `c ∈ bs`;
  * `TapOutput.satisfyLeaf d i` and `InputPlan.ofLeaf d i`: the witness
    spending a compiled output through its `i`-th leaf alone, and the input
    plan using it; `InputPlan.ofBranch` selects the leaf by branch name.

  Checked claims:
  * `TapTree.leaves_balanced`, `TapTree.balanced_isSome`: the balanced tree
    has exactly the given leaves, and exists for every non-empty list.
  * `TapOutput.leaves_ofBranches`: the leaves of an output built from
    branches are, in order, the branches' policies as tapscript leaves.
  * `TapOutput.branch_or_collision_of_verifyScript`: an accepted spend of
    such an output is a key-path spend, makes some branch hold for the
    offer of its stack items, or exhibits a commitment collision.
  * `TapOutput.branch_of_verifyScript`: the same without the collision,
    under `CommitmentBinding`.
  * `TapOutput.verifyScript_of_satisfyLeaf`, `InputPlan.sound_ofLeaf`,
    `InputPlan.sound_ofBranch`: the witness spending one leaf is accepted
    by `verifyScript`, so the plans built from it are sound.
  * `InputPlan.witness_ofBranch_isSome`: the plan of a branch produces a
    witness when the branch holds for the offer of the oracle-signed
    material and the satisfier's items leave room for the branch's peak.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Taproot

/-- Pairwise related lists: every element of the second list is related to
some element of the first. -/
theorem exists_of_forall₂_mem {α γ : Type} {R : α → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → ∀ {y}, y ∈ l₂ → ∃ x ∈ l₁, R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hxy hrest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, hxy⟩
    · obtain ⟨x, hx, hr⟩ := exists_of_forall₂_mem hrest h
      exact ⟨x, by simp [hx], hr⟩

/-- Pairwise related lists, position by position: the element of the second
list at a position of the first is related to it. -/
theorem exists_of_forall₂_getElem? {α γ : Type} {R : α → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → ∀ {i : Nat} {x : α}, l₁[i]? = some x →
      ∃ y, l₂[i]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hxy hrest, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hxy⟩
  | _, _, .cons _ hrest, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact exists_of_forall₂_getElem? hrest h

namespace TapTree

variable {α : Type}

/-- A balanced tree over a list of leaves with at most `n` halvings: split
the list in two halves and build each. -/
def build : Nat → List α → Option (TapTree α)
  | _, [] => none
  | _, [a] => some (leaf a)
  | 0, _ :: _ :: _ => none
  | n + 1, xs@(_ :: _ :: _) => do
    let l ← build n (xs.take (xs.length / 2))
    let r ← build n (xs.drop (xs.length / 2))
    pure (branch l r)

/-- The balanced tree over a non-empty list of leaves: the list split in
halves, recursively. -/
def balanced (xs : List α) : Option (TapTree α) := build xs.length xs

/-- A built tree's leaves are the given list, in order. -/
theorem leaves_build : ∀ {n : Nat} {xs : List α} {t : TapTree α}, build n xs = some t →
    t.leaves = xs
  | _, [], _, h => by simp [build] at h
  | _, [a], t, h => by
    simp only [build, Option.some.injEq] at h
    subst h; rfl
  | 0, _ :: _ :: _, _, h => by simp [build] at h
  | n + 1, a :: b :: rest, t, h => by
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    change l.leaves ++ r.leaves = _
    rw [leaves_build hl, leaves_build hr, List.take_append_drop]

/-- A tree is built from every non-empty list no longer than the number of
halvings allowed. -/
theorem build_isSome : ∀ {n : Nat} {xs : List α}, xs ≠ [] → xs.length ≤ n →
    (build n xs).isSome = true
  | _, [], h, _ => absurd rfl h
  | 0, [_], _, _ => rfl
  | _ + 1, [_], _, _ => rfl
  | 0, _ :: _ :: _, _, hlen => by simp at hlen
  | n + 1, a :: b :: rest, _, hlen => by
    have hl := build_isSome (n := n) (xs := (a :: b :: rest).take ((a :: b :: rest).length / 2))
      (by simp) (by simp at hlen ⊢; omega)
    have hr := build_isSome (n := n) (xs := (a :: b :: rest).drop ((a :: b :: rest).length / 2))
      (by simp; omega) (by simp at hlen ⊢; omega)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
    change (do
      let l ← build n ((a :: b :: rest).take ((a :: b :: rest).length / 2))
      let r ← build n ((a :: b :: rest).drop ((a :: b :: rest).length / 2))
      pure (branch l r)).isSome = true
    rw [hl, hr]
    rfl

/-- The balanced tree's leaves are the given list, in order. -/
theorem leaves_balanced {xs : List α} {t : TapTree α} (h : balanced xs = some t) :
    t.leaves = xs :=
  leaves_build h

/-- A balanced tree is built from every non-empty list. -/
theorem balanced_isSome {xs : List α} (h : xs ≠ []) : (balanced xs).isSome = true :=
  build_isSome h le_rfl

/-- The leaves listed with their paths are the tree's leaves, in order. -/
theorem map_fst_paths (key : α → UInt8 × List UInt8) :
    ∀ t : TapTree α, (t.paths key).map Prod.fst = t.leaves
  | leaf _ => rfl
  | branch l r => by
    simp only [paths, leaves, List.map_append, List.map_map]
    rw [← map_fst_paths key l, ← map_fst_paths key r]
    rfl

end TapTree

/-- One tapscript leaf per policy, in order, when every policy is well
formed (checked by computation). -/
def policyLeaves : List (Policy .bool) → Option (List (LeafSpec stockExec))
  | [] => some []
  | c :: cs => do
    let l ← LeafSpec.policy? c
    let ls ← policyLeaves cs
    pure (l :: ls)

/-- The leaves `policyLeaves` returns are, position by position, the given
policies as tapscript leaves. -/
theorem forall₂_policyLeaves : ∀ {cs : List (Policy .bool)} {ls : List (LeafSpec stockExec)},
    policyLeaves cs = some ls →
      List.Forall₂ (fun c l => ∃ hwf, l = LeafSpec.policy c hwf) cs ls
  | [], ls, h => by
    simp only [policyLeaves, Option.some.injEq] at h
    subst h; exact .nil
  | c :: cs, ls, h => by
    simp only [policyLeaves, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, rest, hrest, rfl⟩ := h
    refine .cons ?_ (forall₂_policyLeaves hrest)
    simp only [LeafSpec.policy?, LeafSpec.cond?] at hl
    split at hl
    · rename_i hwf
      exact ⟨hwf, (Option.some.inj hl).symm⟩
    · cases hl

/-- The tapscript checker of a spend for a revealed leaf script, with the
witness's annex. -/
def leafEnvAt (ctx : SpendContext) (annex : Option (List UInt8)) (script : List UInt8) : Env :=
  Env.tapscript (ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion script)))

namespace TapOutput

variable {exec : LeafExec} {β : Type}

/-- The output with an internal key (none when the key could not be
computed) and a balanced tree with one tapscript leaf per branch, in order,
when every branch is well formed. -/
def ofBranches (key : Option (List UInt8)) (f : β → Policy .bool) (b : β) (bs : List β) :
    Option (TapOutput stockExec) := do
  let k ← key
  let leaves ← policyLeaves ((b :: bs).map f)
  let tree ← TapTree.balanced leaves
  pure ⟨k, some tree⟩

/-- The leaves of an output built from branches are, in order, the branches'
policies as tapscript leaves. -/
theorem leaves_ofBranches {key : Option (List UInt8)} {f : β → Policy .bool} {b : β}
    {bs : List β} {d : TapOutput stockExec} (h : ofBranches key f b bs = some d) :
    List.Forall₂ (fun c l => ∃ hwf, l = LeafSpec.policy (f c) hwf) (b :: bs) d.leaves := by
  simp only [ofBranches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨k, -, ls, hls, t, ht, rfl⟩ := h
  have h₂ := forall₂_policyLeaves hls
  rw [List.forall₂_map_left_iff] at h₂
  simpa [leaves, TapTree.leaves_balanced ht] using h₂

/-- Every leaf of an output built from branches is a branch's policy, and
needs CLTV and CSV. -/
theorem pre_ofBranches {key : Option (List UInt8)} {f : β → Policy .bool} {b : β}
    {bs : List β} {d : TapOutput stockExec} (h : ofBranches key f b bs = some d) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true) :
    ∀ leaf ∈ d.leaves, leaf.Pre flags := by
  intro leaf hl
  obtain ⟨c, -, hwf, rfl⟩ := exists_of_forall₂_mem (leaves_ofBranches h) hl
  exact ⟨hcltv, hcsv⟩

/-- **Accepted spends of an output of branches, with collisions.** For an
output built from branches and compiled, with WITNESS,
TAPROOT, CLTV and CSV active, every spend `verifyScript` accepts under its
scriptPubKey is a key-path spend; or makes some branch hold for the offer
of the spend's stack items under that branch's leaf checker and the
witness's annex; or reveals a script and control block exhibiting a
commitment collision. -/
theorem branch_or_collision_of_verifyScript {key : Option (List UInt8)}
    {f : β → Policy .bool} {b : β} {bs : List β} {d : TapOutput stockExec}
    (hd : ofBranches key f b bs = some d) {odd : Bool}
    {q : List UInt8} (hc : d.compile = some (odd, q)) {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    {ctx : SpendContext} {witness : List (List UInt8)}
    (h : verifyScript flags ctx [] (scriptPubKey q) witness = .ok ()) :
    KeyPathAccepts ctx witness q ∨
      (∃ c stack, (f c).Holds
        (Offer.ofWitness (leafEnvAt ctx (annex? witness) (f c).compile) stack)) ∨
      ∃ (control script : List UInt8) (stack : List (List UInt8)),
        stripAnnex witness = stack.reverse ++ [script, control] ∧
        CommitmentCollision d control script := by
  rw [scriptPubKey, verifyScript_eq_verifyTaproot hwitness htaproot ctx
    (compile_outputKey_length hc) (compile_castToBool hc), verifyTaproot_eq_verifyTaprootWith]
    at h
  rcases accepted_cases hc (pre_ofBranches hd hcltv hcsv) h with
    h | ⟨leaf, control, stack, hm, -, ha⟩ | hcol
  · exact .inl h
  · obtain ⟨path, hp, -⟩ := parse_of_mem_controls hc hm
    obtain ⟨c, -, hwf, rfl⟩ :=
      exists_of_forall₂_mem (leaves_ofBranches hd) (mem_leaves_of_mem_paths hp)
    exact .inr (.inl ⟨c, stack, (LeafSpec.policy (f c) hwf).holds_of_accepts ha⟩)
  · exact .inr (.inr hcol)

/-- **Accepted spends of an output of branches.** Under the compiled
output's `CommitmentBinding`, with WITNESS, TAPROOT, CLTV and CSV active,
every spend `verifyScript` accepts is a key-path spend or makes some branch
hold for the offer of the spend's stack items under that branch's leaf
checker and the witness's annex. -/
theorem branch_of_verifyScript {key : Option (List UInt8)} {f : β → Policy .bool} {b : β}
    {bs : List β} {d : TapOutput stockExec}
    (hd : ofBranches key f b bs = some d) {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) (hbind : d.CommitmentBinding) {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    {ctx : SpendContext} {witness : List (List UInt8)}
    (h : verifyScript flags ctx [] (scriptPubKey q) witness = .ok ()) :
    KeyPathAccepts ctx witness q ∨
      ∃ c stack, (f c).Holds
        (Offer.ofWitness (leafEnvAt ctx (annex? witness) (f c).compile) stack) := by
  rcases branch_or_collision_of_verifyScript hd hc hwitness htaproot hcltv hcsv h with
    h | h | ⟨_, _, _, -, hcol⟩
  · exact .inl h
  · exact .inr h
  · exact absurd hcol (not_commitmentCollision hbind _ _)

/-! ## Spending one leaf -/

/-- The witness spending the `i`-th leaf of an output for a parity: the
leaf's satisfier's stack items (bottom first), its script and its control
block. -/
def leafWitness (d : TapOutput exec) (odd : Bool) (i : Nat) (ctx : SpendContext)
    (signer : Signer) (secrets : List (List UInt8)) : Option (List (List UInt8)) :=
  match (d.controls odd)[i]? with
  | some p => (p.1.satisfy ctx signer secrets).map fun stack => stack.reverse ++ [p.1.script, p.2]
  | none => none

/-- The witness spending the `i`-th leaf of a compiled output. -/
def satisfyLeaf (d : TapOutput exec) (i : Nat) (ctx : SpendContext) (signer : Signer)
    (secrets : List (List UInt8)) : Option (List (List UInt8)) :=
  match d.compile with
  | none => none
  | some (odd, _) => leafWitness d odd i ctx signer secrets

private theorem weightOf_le_append {stack : List (List UInt8)} {s c : List UInt8} :
    (weightOf stack : Int) ≤ witnessSerializedSize (stack.reverse ++ [s, c]) + 50 := by
  have h₁ := weightOf_le_witnessSerializedSize (stack.reverse ++ [s, c])
  have h₂ : weightOf stack ≤ weightOf (stack.reverse ++ [s, c]) := by
    rw [weightOf_append, weightOf_reverse]; omega
  omega

/-- The witness spending one leaf of a compiled output is accepted by
`verifyTaprootWith exec` under the output key, given every leaf's flag
precondition. -/
theorem verifyTaprootWith_of_satisfyLeaf {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {i : Nat} {ctx : SpendContext} {signer : Signer} {secrets : List (List UInt8)}
    {witness : List (List UInt8)} (h : d.satisfyLeaf i ctx signer secrets = some witness) :
    verifyTaprootWith exec flags ctx witness q = .ok () := by
  simp only [satisfyLeaf, hc, leafWitness] at h
  split at h
  · rename_i p hp
    obtain ⟨leaf, control⟩ := p
    have hm : (leaf, control) ∈ d.controls odd := List.mem_of_getElem? hp
    obtain ⟨stack, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    try simp only at hs ⊢
    obtain ⟨path, hpath, hparse⟩ := parse_of_mem_controls hc hm
    obtain ⟨path', -, hctl⟩ := mem_controls_iff.mp hm
    have hannex : annex? (stack.reverse ++ [leaf.script, control]) = none :=
      annex?_eq_none_of_getLast (last := control) (by simp)
        (by rw [hctl]; exact controlBlock_head_ne_annexTag leaf.validVersion _ _ _)
    refine (verifyTaprootWith_eq_ok_iff exec flags ctx _ q).mpr (.inr ⟨_, leaf.script, stack, _,
      by simp [stripAnnex, hannex], hparse, verifyScriptPath_of_mem_controls hc hm, ?_⟩)
    rw [hannex]
    exact leaf.satisfy_sound (hpre leaf (mem_leaves_of_mem_paths hpath)) hs weightOf_le_append
  · cases h

/-- The witness spending one leaf of a compiled stock output is accepted by
`verifyScript` on the compiled scriptPubKey with an empty scriptSig, given
WITNESS, TAPROOT and every leaf's flag precondition. -/
theorem verifyScript_of_satisfyLeaf {d : TapOutput stockExec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) {i : Nat}
    {ctx : SpendContext} {signer : Signer} {secrets : List (List UInt8)}
    {witness : List (List UInt8)} (h : d.satisfyLeaf i ctx signer secrets = some witness) :
    verifyScript flags ctx [] (scriptPubKey q) witness = .ok () := by
  rw [scriptPubKey, verifyScript_eq_verifyTaproot hwitness htaproot ctx
    (compile_outputKey_length hc) (compile_castToBool hc), verifyTaproot_eq_verifyTaprootWith]
  exact verifyTaprootWith_of_satisfyLeaf hc hpre h

/-- The one-leaf satisfier of a compiled output returns a witness when the
`i`-th leaf is satisfiable. -/
theorem satisfyLeaf_isSome {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {i : Nat} {leaf : LeafSpec exec}
    (hi : d.leaves[i]? = some leaf) {ctx : SpendContext} {signer : Signer}
    {secrets : List (List UInt8)} (hsat : leaf.Satisfiable ctx signer secrets) :
    (d.satisfyLeaf i ctx signer secrets).isSome = true := by
  have hfst : (d.controls odd).map Prod.fst = d.leaves := by
    simp only [controls, paths, leaves, List.map_map]
    split
    · rfl
    · rename_i t _
      rw [← TapTree.map_fst_paths LeafSpec.key t]
      rfl
  have hget : ((d.controls odd)[i]?).map Prod.fst = some leaf := by
    rw [← List.getElem?_map, hfst, hi]
  obtain ⟨p, hp, hl⟩ := Option.map_eq_some_iff.mp hget
  subst hl
  obtain ⟨stack, hs⟩ := Option.isSome_iff_exists.mp (p.1.satisfy_complete hsat)
  simp [satisfyLeaf, hc, leafWitness, hp, hs]

end TapOutput

namespace InputPlan

variable {exec : LeafExec} {β : Type}

/-- The plan spending a compiled output through its `i`-th leaf alone, of an
amount at an outpoint, with a signing oracle and secrets. -/
def ofLeaf (d : TapOutput exec) (i : Nat) (prevout : OutPoint) (sequence : UInt32)
    (amount : UInt64) (signer : Signer) (secrets : List (List UInt8)) : Option InputPlan :=
  (d.txOut amount).map fun out =>
    ⟨prevout, sequence, out, fun ctx => d.satisfyLeaf i ctx signer secrets⟩

/-- A plan spending one leaf of a compiled stock output is sound, given
WITNESS, TAPROOT and every leaf's flag precondition. -/
theorem sound_ofLeaf {d : TapOutput stockExec} {i : Nat} {prevout : OutPoint}
    {sequence : UInt32} {amount : UInt64} {signer : Signer} {secrets : List (List UInt8)}
    {plan : InputPlan} (h : ofLeaf d i prevout sequence amount signer secrets = some plan)
    {flags : Flags} (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) : plan.Sound flags := by
  simp only [ofLeaf, Option.map_eq_some_iff] at h
  obtain ⟨out, hout, rfl⟩ := h
  obtain ⟨odd, q, hc, -, hspk⟩ := TapOutput.txOut_scriptPubKey hout
  intro ctx witness hw
  rw [hspk]
  exact TapOutput.verifyScript_of_satisfyLeaf hc hwitness htaproot hpre hw

/-- The plan spending the output built from branches through the leaf of
branch `c`. -/
def ofBranch [DecidableEq β] (key : Option (List UInt8)) (f : β → Policy .bool) (b : β)
    (bs : List β) (c : β) (prevout : OutPoint) (sequence : UInt32) (amount : UInt64)
    (signer : Signer) (secrets : List (List UInt8)) : Option InputPlan :=
  (TapOutput.ofBranches key f b bs).bind fun d =>
    ofLeaf d ((b :: bs).idxOf c) prevout sequence amount signer secrets

/-- **Branch plans are sound.** A plan spending an output built from branches
through one branch's leaf is sound under WITNESS, TAPROOT, CLTV and CSV:
every witness it produces is accepted by `verifyScript`. -/
theorem sound_ofBranch [DecidableEq β] {key : Option (List UInt8)} {f : β → Policy .bool}
    {b : β} {bs : List β} {c : β} {prevout : OutPoint} {sequence : UInt32} {amount : UInt64}
    {signer : Signer} {secrets : List (List UInt8)} {plan : InputPlan}
    (h : ofBranch key f b bs c prevout sequence amount signer secrets = some plan)
    {flags : Flags} (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true) :
    plan.Sound flags := by
  simp only [ofBranch, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, hp⟩ := h
  exact sound_ofLeaf hp hwitness htaproot (TapOutput.pre_ofBranches hd hcltv hcsv)

/-- **Branch plans produce witnesses.** For a compiled output built from
branches (every name listed), the plan of branch `c` produces a witness for
a spend when `c` holds for the offer of the oracle-signed material for its
leaf and the satisfier's items for it leave room for its peak. -/
theorem witness_ofBranch_isSome [DecidableEq β] {key : Option (List UInt8)}
    {f : β → Policy .bool} {b : β} {bs : List β} (hall : ∀ c, c ∈ b :: bs)
    {d : TapOutput stockExec} (hd : TapOutput.ofBranches key f b bs = some d) {odd : Bool}
    {q : List UInt8} (hc : d.compile = some (odd, q)) {c : β} {prevout : OutPoint}
    {sequence : UInt32} {amount : UInt64} {signer : Signer} {secrets : List (List UInt8)}
    {plan : InputPlan}
    (h : ofBranch key f b bs c prevout sequence amount signer secrets = some plan)
    (ctx : SpendContext)
    (hholds : (f c).Holds (Offer.ofMaterial (leafEnv ctx (f c).compile)
      (signedMaterial ctx (f c).compile signer secrets)))
    (hroom : ∀ stack, (f c).satisfy (leafEnv ctx (f c).compile)
      (signedMaterial ctx (f c).compile signer secrets) = some stack →
      stack.length + (f c).peak ≤ 1000) :
    (plan.witness ctx).isSome = true := by
  simp only [ofBranch, hd, ofLeaf, Option.bind, Option.map_eq_some_iff] at h
  obtain ⟨out, -, rfl⟩ := h
  have hidx : (b :: bs)[(b :: bs).idxOf c]? = some c := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hall c)), List.getElem_idxOf]
  obtain ⟨leaf, hleaf, hwf, rfl⟩ := exists_of_forall₂_getElem? (TapOutput.leaves_ofBranches hd)
    hidx
  exact TapOutput.satisfyLeaf_isSome hc hleaf ⟨hholds, hroom⟩

end InputPlan

end LeanScript
