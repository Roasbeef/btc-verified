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
  loop states the verdict for the mode with the bit cleared) and MINIMALIF
  (`refines_opcodeIf_strict`, `refines_opcodeNotIf_strict`) and the three
  witness-program DISCOURAGE bits (`Setup.wpVerifyWitnessProgram_any`). It
  is implied by `PolicyOff`, and with those eight bits clear it implies
  `PolicyOff`.

  Checked claims:
  * `PolicyOff.toMinimal`: `PolicyOff` implies `PolicyOffMinimal`.
  * `PolicyOffMinimal.toPolicyOff`: `PolicyOffMinimal` and clear
    MINIMALDATA, SIGPUSHONLY, DISCOURAGE_UPGRADABLE_NOPS, CLEANSTACK,
    MINIMALIF and witness-program DISCOURAGE bits give `PolicyOff`.
  * `PolicyOffMinimal.constScriptCode`: that policy bit is clear under
    `PolicyOffMinimal`.
-/

namespace Perennial
namespace TxscriptEngine

/-- The btcd policy bits the accept-only loop still assumes clear: all but
`ScriptVerifyMinimalData`, `ScriptVerifySigPushOnly`,
`ScriptDiscourageUpgradableNops`, `ScriptVerifyCleanStack`,
`ScriptVerifyMinimalIf` and the three witness-program DISCOURAGE bits. -/
def policyFlagsMinimal : List (BitVec 32) :=
  [flagLowS, flagNullFail, flagStrictEncoding, flagWitnessPubKeyType,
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
DISCOURAGE_UPGRADABLE_NOPS, CLEANSTACK, MINIMALIF and witness-program
DISCOURAGE bits clear, every policy bit is clear. -/
theorem PolicyOffMinimal.toPolicyOff {w : BitVec 32} (h : PolicyOffMinimal w)
    (hm : hasFlagBit w flagMinimalData = false) (hs : hasFlagBit w flagSigPushOnly = false)
    (hn : hasFlagBit w flagDiscourageUpgradableNops = false)
    (hc : hasFlagBit w flagCleanStack = false) (hi : hasFlagBit w flagMinimalIf = false)
    (hw : hasFlagBit w flagDiscourageUpgradeableWitnessProgram = false)
    (ho : hasFlagBit w flagDiscourageOpSuccess = false)
    (hv : hasFlagBit w flagDiscourageUpgradeableTaprootVersion = false) : PolicyOff w := by
  intro f hf
  simp only [policyFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  all_goals first
    | exact hm
    | exact hs
    | exact hn
    | exact hc
    | exact hi
    | exact hw
    | exact ho
    | exact hv
    | exact h _ (by decide)

/-- Under `PolicyOffMinimal`, `ScriptVerifyConstScriptCode` is clear. -/
theorem PolicyOffMinimal.constScriptCode {w : BitVec 32} (h : PolicyOffMinimal w) :
    hasFlagBit w flagConstScriptCode = false := h _ (by decide)

end TxscriptEngine
end Perennial
