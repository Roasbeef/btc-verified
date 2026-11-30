import Txscript.Engine.Flags

/-!
  # Policy bits other than MINIMALDATA

  `PolicyOff w` (`Flags.lean`) clears every policy bit of the flag word,
  `ScriptVerifyMinimalData` included. The handler theorems with MINIMALDATA
  on assume every *other* policy bit clear: `PolicyOffMinimal w`. It is
  implied by `PolicyOff`, and with the MINIMALDATA bit clear it implies
  `PolicyOff`.

  Checked claims:
  * `PolicyOff.toMinimal`: `PolicyOff` implies `PolicyOffMinimal`.
  * `PolicyOffMinimal.toPolicyOff`: `PolicyOffMinimal` and a clear
    MINIMALDATA bit give `PolicyOff`.
  * `PolicyOffMinimal.discourageUpgradableNops`, `PolicyOffMinimal.minimalIf`,
    `PolicyOffMinimal.constScriptCode`: those policy bits are clear under
    `PolicyOffMinimal`.
-/

namespace Perennial
namespace TxscriptEngine

/-- The thirteen btcd policy bits other than `ScriptVerifyMinimalData`. -/
def policyFlagsMinimal : List (BitVec 32) :=
  [flagDiscourageUpgradableNops, flagCleanStack, flagLowS, flagNullFail,
    flagSigPushOnly, flagStrictEncoding, flagDiscourageUpgradeableWitnessProgram, flagMinimalIf,
    flagWitnessPubKeyType, flagDiscourageUpgradeableTaprootVersion, flagDiscourageOpSuccess,
    flagDiscourageUpgradeablePubkeyType, flagConstScriptCode]

/-- Every policy bit of the flag word other than `ScriptVerifyMinimalData` is
clear. -/
def PolicyOffMinimal (w : BitVec 32) : Prop := ∀ f ∈ policyFlagsMinimal, hasFlagBit w f = false

/-- With every policy bit clear, every policy bit other than MINIMALDATA is
clear. -/
theorem PolicyOff.toMinimal {w : BitVec 32} (h : PolicyOff w) : PolicyOffMinimal w := by
  intro f hf
  simp only [policyFlagsMinimal, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact h _ (by decide)

/-- With every policy bit other than MINIMALDATA clear and the MINIMALDATA
bit clear, every policy bit is clear. -/
theorem PolicyOffMinimal.toPolicyOff {w : BitVec 32} (h : PolicyOffMinimal w)
    (hm : hasFlagBit w flagMinimalData = false) : PolicyOff w := by
  intro f hf
  simp only [policyFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  all_goals first | exact hm | exact h _ (by decide)

/-- Under `PolicyOffMinimal`, `ScriptDiscourageUpgradableNops` is clear. -/
theorem PolicyOffMinimal.discourageUpgradableNops {w : BitVec 32} (h : PolicyOffMinimal w) :
    hasFlagBit w flagDiscourageUpgradableNops = false := h _ (by decide)

/-- Under `PolicyOffMinimal`, `ScriptVerifyMinimalIf` is clear. -/
theorem PolicyOffMinimal.minimalIf {w : BitVec 32} (h : PolicyOffMinimal w) :
    hasFlagBit w flagMinimalIf = false := h _ (by decide)

/-- Under `PolicyOffMinimal`, `ScriptVerifyConstScriptCode` is clear. -/
theorem PolicyOffMinimal.constScriptCode {w : BitVec 32} (h : PolicyOffMinimal w) :
    hasFlagBit w flagConstScriptCode = false := h _ (by decide)

end TxscriptEngine
end Perennial
