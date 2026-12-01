import Txscript.Engine.Flags

/-!
  # Policy bits other than MINIMALDATA

  `PolicyOff w` (`Flags.lean`) clears every policy bit of the flag word,
  `ScriptVerifyMinimalData` included. The handler theorems with MINIMALDATA
  on assume the policy bits they or the loop read clear: `PolicyOffMinimal
  w`, every policy bit other than MINIMALDATA, SIGPUSHONLY (which only
  `NewEngine` reads, `Setup.wpNewEngine_policy`),
  DISCOURAGE_UPGRADABLE_NOPS (whose handlers are accept-only with it free,
  `refines_opcodeNop_strict` and the lock-time `…_strict` theorems) and
  CLEANSTACK (read by `NewEngine` and the final `CheckErrorCondition`; the
  loop states the verdict for the mode with the bit cleared). It is implied
  by `PolicyOff`, and with those four bits clear it implies `PolicyOff`.

  Checked claims:
  * `PolicyOff.toMinimal`: `PolicyOff` implies `PolicyOffMinimal`.
  * `PolicyOffMinimal.toPolicyOff`: `PolicyOffMinimal` and clear
    MINIMALDATA, SIGPUSHONLY, DISCOURAGE_UPGRADABLE_NOPS and CLEANSTACK bits
    give `PolicyOff`.
  * `PolicyOffMinimal.minimalIf`, `PolicyOffMinimal.constScriptCode`: those
    policy bits are clear under `PolicyOffMinimal`.
-/

namespace Perennial
namespace TxscriptEngine

/-- The btcd policy bits the accept-only loop still assumes clear: all but
`ScriptVerifyMinimalData`, `ScriptVerifySigPushOnly`,
`ScriptDiscourageUpgradableNops` and `ScriptVerifyCleanStack`. -/
def policyFlagsMinimal : List (BitVec 32) :=
  [flagLowS, flagNullFail,
    flagStrictEncoding, flagDiscourageUpgradeableWitnessProgram, flagMinimalIf,
    flagWitnessPubKeyType, flagDiscourageUpgradeableTaprootVersion, flagDiscourageOpSuccess,
    flagDiscourageUpgradeablePubkeyType, flagConstScriptCode]

/-- Every policy bit of `policyFlagsMinimal` is clear. -/
def PolicyOffMinimal (w : BitVec 32) : Prop := ∀ f ∈ policyFlagsMinimal, hasFlagBit w f = false

/-- With every policy bit clear, every policy bit other than MINIMALDATA is
clear. -/
theorem PolicyOff.toMinimal {w : BitVec 32} (h : PolicyOff w) : PolicyOffMinimal w := by
  intro f hf
  simp only [policyFlagsMinimal, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact h _ (by decide)

/-- With `PolicyOffMinimal` and the MINIMALDATA, SIGPUSHONLY,
DISCOURAGE_UPGRADABLE_NOPS and CLEANSTACK bits clear, every policy bit is
clear. -/
theorem PolicyOffMinimal.toPolicyOff {w : BitVec 32} (h : PolicyOffMinimal w)
    (hm : hasFlagBit w flagMinimalData = false) (hs : hasFlagBit w flagSigPushOnly = false)
    (hn : hasFlagBit w flagDiscourageUpgradableNops = false)
    (hc : hasFlagBit w flagCleanStack = false) : PolicyOff w := by
  intro f hf
  simp only [policyFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  all_goals first | exact hm | exact hs | exact hn | exact hc | exact h _ (by decide)

/-- Under `PolicyOffMinimal`, `ScriptVerifyMinimalIf` is clear. -/
theorem PolicyOffMinimal.minimalIf {w : BitVec 32} (h : PolicyOffMinimal w) :
    hasFlagBit w flagMinimalIf = false := h _ (by decide)

/-- Under `PolicyOffMinimal`, `ScriptVerifyConstScriptCode` is clear. -/
theorem PolicyOffMinimal.constScriptCode {w : BitVec 32} (h : PolicyOffMinimal w) :
    hasFlagBit w flagConstScriptCode = false := h _ (by decide)

end TxscriptEngine
end Perennial
