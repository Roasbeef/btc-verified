import LeanScript.Sign

/-!
  # Policies with named branches

  The `policy` command (`Surface/Command.lean`) writes a policy as a list of
  named branches, each a list of requirements. It defines the policy as the
  nested `orIf` a hand-written term would use, and states every fact about
  it through the generic definitions here, proved once for any list of
  branch names:

  * `Policy.ofBranches f b bs`: the branches `f b`, `f c` for `c ∈ bs`,
    joined by `orIf` nested to the right (`OP_IF f b OP_ELSE … OP_ENDIF`);
  * `Policy.satisfyBranch f env m b bs c`: the witness items spending the
    policy through branch `c`: the selectors that reach it (`[0x01]` to take
    a branch, the empty string to pass it) above the items of `Cond.satisfy`
    for that branch alone.

  Checked claims:
  * `Policy.holds_ofBranches`: the policy holds for an offer exactly when
    some branch does.
  * `Policy.holds_ofBranches_iff`: the same, quantified over the branch
    type when every name is listed.
  * `Policy.eval_of_satisfyBranch`: the branch satisfier's items make the
    whole policy evaluate to true.
  * `Policy.satisfyBranch_isSome`: the branch satisfier succeeds when the
    branch holds for the material's offer.
  * `Policy.branch_of_verifyTaproot`: an accepted leaf spend of the policy
    makes some branch hold for the offer of its stack items.
  * `Policy.verifyTaproot_of_satisfyBranch`: the branch satisfier's items,
    as a complete leaf witness, are accepted by `verifyTaproot`.
-/

namespace LeanScript

open BtcLean BtcLean.Script

namespace Policy

variable {β : Type}

/-- The policy choosing among branches: `f b` and the `f c` for `c ∈ bs`,
in order, joined by `orIf` nested to the right. -/
def ofBranches (f : β → Policy .bool) : β → List β → Policy .bool
  | b, [] => f b
  | b, c :: cs => .orIf (f b) (ofBranches f c cs)

/-- The witness items (top first) spending `ofBranches f b bs` through the
branch `c`: a selector for each branch before it and, unless it is the last,
the selector `[0x01]` taking it, above the satisfier's items for `f c`.
`none` when `c` is not listed or its satisfier fails. -/
def satisfyBranch [DecidableEq β] (f : β → Policy .bool) (env : Env) (m : Material) :
    β → List β → β → Option (List (List UInt8))
  | b, [], c => if c = b then (f b).satisfy env m else none
  | b, d :: ds, c =>
    if c = b then ((f b).satisfy env m).map ([1] :: ·)
    else (satisfyBranch f env m d ds c).map ([] :: ·)

/-- The policy of named branches holds for an offer exactly when one of
the listed branches does. -/
theorem holds_ofBranches (f : β → Policy .bool) {offer : Offer} :
    ∀ (b : β) (bs : List β), (ofBranches f b bs).Holds offer ↔ ∃ c ∈ b :: bs, (f c).Holds offer
  | b, [] => by simp [ofBranches]
  | b, c :: cs => by
    have ih := holds_ofBranches f (offer := offer) c cs
    simp only [ofBranches, Policy.Holds, Cond.Holds] at ih ⊢
    rw [ih]
    simp

/-- When every branch name is listed, the policy of named branches holds for
an offer exactly when some branch does. -/
theorem holds_ofBranches_iff (f : β → Policy .bool) {b : β} {bs : List β}
    (hall : ∀ c, c ∈ b :: bs) {offer : Offer} :
    (ofBranches f b bs).Holds offer ↔ ∃ c, (f c).Holds offer := by
  rw [holds_ofBranches]
  exact ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, hall c, h⟩⟩

/-- The items the branch satisfier returns make the policy of named branches
evaluate to true. -/
theorem eval_of_satisfyBranch [DecidableEq β] (f : β → Policy .bool) (env : Env)
    (m : Material) (c : β) :
    ∀ {b : β} {bs : List β} {w : List (List UInt8)}, satisfyBranch f env m b bs c = some w →
      (ofBranches f b bs).Eval env w true
  | b, [], w, h => by
    simp only [satisfyBranch] at h
    split at h
    · exact Cond.satisfy_sound Prim.spec env m (f b) h
    · cases h
  | b, d :: ds, w, h => by
    simp only [satisfyBranch] at h
    split at h
    · obtain ⟨wa, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨[1], wa, rfl, .inl ⟨Cond.selects_one env, Cond.satisfy_sound Prim.spec env m _ hs⟩⟩
    · obtain ⟨wr, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨[], wr, rfl, .inr ⟨Cond.selects_nil env, eval_of_satisfyBranch f env m c hs⟩⟩

/-- The branch satisfier succeeds for a listed branch that holds for the
offer of the material. -/
theorem satisfyBranch_isSome [DecidableEq β] (f : β → Policy .bool) (env : Env)
    (m : Material) {c : β} (hc : (f c).Holds (Offer.ofMaterial env m)) :
    ∀ {b : β} {bs : List β}, c ∈ b :: bs → (satisfyBranch f env m b bs c).isSome = true
  | b, [], hm => by
    have : c = b := by simpa using hm
    subst this
    simpa [satisfyBranch] using Cond.satisfy_complete Prim.spec env m (f c) hc
  | b, d :: ds, hm => by
    simp only [satisfyBranch]
    split_ifs with hcb
    · subst hcb
      simpa using Cond.satisfy_complete Prim.spec env m (f c) hc
    · have hm' : c ∈ d :: ds := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h hcb
        · exact h
      simpa using satisfyBranch_isSome f env m hc hm'

/-- **Accepted leaf spends, by branch.** An accepted script-path spend of a
well-formed policy of named branches (a control block of
leaf version `0xc0` proving the compiled leaf against the program; TAPROOT,
CLTV and CSV active) makes some branch hold for the offer of its stack items
under the leaf's checker. -/
theorem branch_of_verifyTaproot (f : β → Policy .bool) {b : β} {bs : List β}
    (hwf : (ofBranches f b bs).wellFormed = true) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control (ofBranches f b bs).compile = true)
    {stack : List (List UInt8)}
    (h : verifyTaproot flags ctx (Leaf.witness stack (ofBranches f b bs).compile control)
      program = .ok ()) :
    ∃ c, (f c).Holds (Offer.ofWitness (leafEnv ctx (ofBranches f b bs).compile) stack) :=
  let ⟨c, _, hc⟩ := (holds_ofBranches f b bs).mp
    (holds_of_verifyTaproot _ hwf hcltv hcsv ctx hcb hversion hpath h)
  ⟨c, hc⟩

/-- **Branch spends are accepted.** For a well-formed policy of named
branches whose compiled leaf a control block of leaf version `0xc0` proves
against the program, with TAPROOT, CLTV and CSV active: the items the
branch satisfier returns on oracle-signed material, given room for the
policy's peak, make a complete witness `verifyTaproot` accepts. -/
theorem verifyTaproot_of_satisfyBranch [DecidableEq β] (f : β → Policy .bool) {b : β}
    {bs : List β} (hwf : (ofBranches f b bs).wellFormed = true) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control (ofBranches f b bs).compile = true)
    (signer : Signer) (preimages : List (List UInt8)) (c : β) {stack : List (List UInt8)}
    (hs : satisfyBranch f (leafEnv ctx (ofBranches f b bs).compile)
      (signedMaterial ctx (ofBranches f b bs).compile signer preimages) b bs c = some stack)
    (hroom : stack.length + (ofBranches f b bs).peak ≤ 1000) :
    verifyTaproot flags ctx (Leaf.witness stack (ofBranches f b bs).compile control) program =
      .ok () :=
  (Leaf.verifyTaproot_iff Prim.spec _ hwf hcltv hcsv ctx hcb hversion hpath hroom).mpr
    (eval_of_satisfyBranch f _ _ c hs)

end Policy

end LeanScript
