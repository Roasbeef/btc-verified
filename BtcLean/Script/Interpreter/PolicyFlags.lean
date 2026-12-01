/-!
  # Policy script verification flags

  The fourteen script verification flags of Bitcoin Core v28.0 that are relay
  policy rather than consensus (`src/script/interpreter.h:45-149`). Each one
  only adds a way for a script to fail; none changes a result otherwise.
  The consensus flags stay in `Flags`, which every consensus definition
  takes; the policy-aware definitions (`evalWith`, `verifyScriptWith`,
  `scriptCheckWith`) take a `PolicyFlags` as well, and with
  `PolicyFlags.none` they are the consensus definitions.

  `p ≤ q` says every policy flag on in `p` is on in `q`.

  Checked claims:
  * `PolicyFlags.none_le`: `PolicyFlags.none` is below every policy set.
  * `PolicyFlags.le_refl`, `PolicyFlags.le_trans`: `≤` is a preorder.
-/

namespace BtcLean.Script

/-- The policy script verification flags, one field per
`SCRIPT_VERIFY_*` bit that is not a soft fork. -/
structure PolicyFlags where
  /-- `SCRIPT_VERIFY_STRICTENC` (bit 1). -/
  strictEnc : Bool
  /-- `SCRIPT_VERIFY_LOW_S` (bit 3). -/
  lowS : Bool
  /-- `SCRIPT_VERIFY_SIGPUSHONLY` (bit 5). -/
  sigPushOnly : Bool
  /-- `SCRIPT_VERIFY_MINIMALDATA` (bit 6). -/
  minimalData : Bool
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS` (bit 7). -/
  discourageUpgradableNops : Bool
  /-- `SCRIPT_VERIFY_CLEANSTACK` (bit 8). -/
  cleanStack : Bool
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM` (bit 12). -/
  discourageUpgradableWitnessProgram : Bool
  /-- `SCRIPT_VERIFY_MINIMALIF` (bit 13). -/
  minimalIf : Bool
  /-- `SCRIPT_VERIFY_NULLFAIL` (bit 14). -/
  nullFail : Bool
  /-- `SCRIPT_VERIFY_WITNESS_PUBKEYTYPE` (bit 15). -/
  witnessPubkeyType : Bool
  /-- `SCRIPT_VERIFY_CONST_SCRIPTCODE` (bit 16). -/
  constScriptcode : Bool
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_TAPROOT_VERSION` (bit 18). -/
  discourageUpgradableTaprootVersion : Bool
  /-- `SCRIPT_VERIFY_DISCOURAGE_OP_SUCCESS` (bit 19). -/
  discourageOpSuccess : Bool
  /-- `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_PUBKEYTYPE` (bit 20). -/
  discourageUpgradablePubkeyType : Bool
  deriving DecidableEq

namespace PolicyFlags

/-- Every policy flag off: the consensus rule. -/
def none : PolicyFlags :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false, false,
    false⟩

/-- Every policy flag on. -/
def all : PolicyFlags :=
  ⟨true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩

/-- `p ≤ q`: every policy flag on in `p` is on in `q`. -/
def Le (p q : PolicyFlags) : Prop :=
  (p.strictEnc → q.strictEnc) ∧ (p.lowS → q.lowS) ∧ (p.sigPushOnly → q.sigPushOnly) ∧
  (p.minimalData → q.minimalData) ∧
  (p.discourageUpgradableNops → q.discourageUpgradableNops) ∧
  (p.cleanStack → q.cleanStack) ∧
  (p.discourageUpgradableWitnessProgram → q.discourageUpgradableWitnessProgram) ∧
  (p.minimalIf → q.minimalIf) ∧ (p.nullFail → q.nullFail) ∧
  (p.witnessPubkeyType → q.witnessPubkeyType) ∧ (p.constScriptcode → q.constScriptcode) ∧
  (p.discourageUpgradableTaprootVersion → q.discourageUpgradableTaprootVersion) ∧
  (p.discourageOpSuccess → q.discourageOpSuccess) ∧
  (p.discourageUpgradablePubkeyType → q.discourageUpgradablePubkeyType)

/-- Policy sets ordered by inclusion of the flags that are on. -/
instance instLEPolicyFlags : LE PolicyFlags := ⟨Le⟩

/-- Inclusion of policy sets is decidable. -/
instance instDecidableLePolicyFlags (p q : PolicyFlags) : Decidable (p ≤ q) := by
  change Decidable (Le p q)
  unfold Le
  infer_instance

/-- `PolicyFlags.none` is below every policy set. -/
theorem none_le (p : PolicyFlags) : none ≤ p := by
  change Le _ _
  simp [Le, none]

/-- Every policy set is below itself. -/
theorem le_refl (p : PolicyFlags) : p ≤ p := by
  change Le _ _
  simp [Le]

/-- Inclusion of policy sets is transitive. -/
theorem le_trans {p q r : PolicyFlags} (h₁ : p ≤ q) (h₂ : q ≤ r) : p ≤ r := by
  change Le _ _ at h₁ h₂ ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h₂
  exact ⟨b1 ∘ a1, b2 ∘ a2, b3 ∘ a3, b4 ∘ a4, b5 ∘ a5, b6 ∘ a6, b7 ∘ a7, b8 ∘ a8, b9 ∘ a9,
    b10 ∘ a10, b11 ∘ a11, b12 ∘ a12, b13 ∘ a13, b14 ∘ a14⟩

end PolicyFlags

end BtcLean.Script
