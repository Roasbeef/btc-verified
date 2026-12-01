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
  witness-program DISCOURAGE bits (`Setup.wpVerifyWitnessProgram_any`) and
  CONST_SCRIPTCODE (`executeOpcode`'s `OP_CODESEPARATOR` test and the legacy
  `OP_CHECKSIG`/`OP_CHECKMULTISIG` removal tests return an error with it set,
  `refines_executeOpcode_minimal` and the accept-only signature handlers) and
  NULLFAIL (the signature handlers return `ErrNullFail` with it set) and the
  encoding bits STRICTENC, LOW_S and WITNESS_PUBKEYTYPE (the handlers return
  the encoding checks' errors). It is implied by `PolicyOff`, and with those
  thirteen bits clear it implies `PolicyOff`.

  ## The signature policy bits

  The Go-order models of the signature opcodes (`Sig/`) read six policy
  bits: CONST_SCRIPTCODE, STRICTENC, LOW_S, NULLFAIL, WITNESS_PUBKEYTYPE and
  DISCOURAGE_UPGRADEABLE_PUBKEYTYPE (`sigPolicyFlags`). Their exact
  comparisons with the rule assume the six clear (`SigPolicyOff`).
  `sigClear w` is the word with the six cleared: it keeps every other bit,
  so the rule's flags `flagsOf` are unchanged, and it satisfies
  `SigPolicyOff`. The accept-only handler theorems compare a model run
  under `w` with one under `sigClear w` (`Sig/PolicyClear.lean`).

  Checked claims:
  * `PolicyOff.toMinimal`: `PolicyOff` implies `PolicyOffMinimal`.
  * `PolicyOffMinimal.toPolicyOff`: `PolicyOffMinimal` and clear
    MINIMALDATA, SIGPUSHONLY, DISCOURAGE_UPGRADABLE_NOPS, CLEANSTACK,
    MINIMALIF, witness-program DISCOURAGE, CONST_SCRIPTCODE, NULLFAIL and
    encoding bits give
    `PolicyOff`.
  * `PolicyOff.toSigPolicyOff`: `PolicyOff` implies `SigPolicyOff`.
  * `sigPolicyOff_sigClear`: `sigClear w` has the six bits clear.
  * `hasFlagBit_sigClear`: `sigClear` keeps every flag bit outside the six.
  * `flagsOf_sigClear`: `sigClear` keeps the rule's flags.
-/

namespace Perennial
namespace TxscriptEngine

/-- The btcd policy bits the accept-only loop still assumes clear: all but
`ScriptVerifyMinimalData`, `ScriptVerifySigPushOnly`,
`ScriptDiscourageUpgradableNops`, `ScriptVerifyCleanStack`,
`ScriptVerifyMinimalIf`, the three witness-program DISCOURAGE bits,
`ScriptVerifyConstScriptCode`, `ScriptVerifyNullFail`, `ScriptVerifyStrictEncoding`,
`ScriptVerifyLowS`, `ScriptVerifyWitnessPubKeyType` and
`ScriptVerifyDiscourageUpgradeablePubkeyType`: none. -/
def policyFlagsMinimal : List (BitVec 32) := []

/-- Every policy bit of `policyFlagsMinimal` is clear. -/
def PolicyOffMinimal (w : BitVec 32) : Prop := ∀ f ∈ policyFlagsMinimal, hasFlagBit w f = false

/-- With every policy bit clear, every policy bit of `policyFlagsMinimal` is
clear. -/
theorem PolicyOff.toMinimal {w : BitVec 32} (_h : PolicyOff w) : PolicyOffMinimal w := by
  intro f hf
  simp [policyFlagsMinimal] at hf

/-- With `PolicyOffMinimal` and the MINIMALDATA, SIGPUSHONLY,
DISCOURAGE_UPGRADABLE_NOPS, CLEANSTACK, MINIMALIF, witness-program
DISCOURAGE and CONST_SCRIPTCODE bits clear, every policy bit is clear. -/
theorem PolicyOffMinimal.toPolicyOff {w : BitVec 32} (_h : PolicyOffMinimal w)
    (hm : hasFlagBit w flagMinimalData = false) (hs : hasFlagBit w flagSigPushOnly = false)
    (hn : hasFlagBit w flagDiscourageUpgradableNops = false)
    (hc : hasFlagBit w flagCleanStack = false) (hi : hasFlagBit w flagMinimalIf = false)
    (hw : hasFlagBit w flagDiscourageUpgradeableWitnessProgram = false)
    (ho : hasFlagBit w flagDiscourageOpSuccess = false)
    (hv : hasFlagBit w flagDiscourageUpgradeableTaprootVersion = false)
    (hk : hasFlagBit w flagConstScriptCode = false)
    (hnf : hasFlagBit w flagNullFail = false) (hl : hasFlagBit w flagLowS = false)
    (hse : hasFlagBit w flagStrictEncoding = false)
    (hwp : hasFlagBit w flagWitnessPubKeyType = false)
    (hd : hasFlagBit w flagDiscourageUpgradeablePubkeyType = false) : PolicyOff w := by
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
    | exact hk
    | exact hnf
    | exact hl
    | exact hse
    | exact hwp
    | exact hd

/-- Every flag word satisfies `PolicyOffMinimal`: no policy bit is left in
`policyFlagsMinimal`. -/
theorem policyOffMinimal_any (w : BitVec 32) : PolicyOffMinimal w := by
  intro f hf
  simp [policyFlagsMinimal] at hf

/-- The six policy bits the signature opcodes read (module header). -/
def sigPolicyFlags : List (BitVec 32) :=
  [flagLowS, flagNullFail, flagStrictEncoding, flagWitnessPubKeyType,
    flagDiscourageUpgradeablePubkeyType, flagConstScriptCode]

/-- Every signature policy bit is clear. -/
def SigPolicyOff (w : BitVec 32) : Prop := ∀ f ∈ sigPolicyFlags, hasFlagBit w f = false

/-- With every policy bit clear, every signature policy bit is clear. -/
theorem PolicyOff.toSigPolicyOff {w : BitVec 32} (h : PolicyOff w) : SigPolicyOff w := by
  intro f hf
  simp only [sigPolicyFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact h _ (by decide)

/-- The six signature policy bits as one mask. -/
abbrev sigPolicyMask : BitVec 32 := 0x188A80

/-- The flag word with the six signature policy bits cleared (module
header). -/
def sigClear (w : BitVec 32) : BitVec 32 := w &&& ~~~sigPolicyMask

/-- `sigClear w` has every signature policy bit clear. -/
theorem sigPolicyOff_sigClear (w : BitVec 32) : SigPolicyOff (sigClear w) := by
  intro f hf
  simp only [sigPolicyFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  unfold hasFlagBit sigClear
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (rw [BitVec.and_assoc, show ~~~sigPolicyMask &&& _ = 0#32 by decide,
    BitVec.and_zero]; decide)

/-- `sigClear` keeps every flag bit outside the six signature policy bits. -/
theorem hasFlagBit_sigClear (w f : BitVec 32) (hf : ~~~sigPolicyMask &&& f = f) :
    hasFlagBit (sigClear w) f = hasFlagBit w f := by
  unfold hasFlagBit sigClear
  rw [BitVec.and_assoc, hf]

/-- `sigClear` keeps the rule's flags. -/
theorem flagsOf_sigClear (w : BitVec 32) : flagsOf (sigClear w) = flagsOf w := by
  unfold flagsOf
  rw [hasFlagBit_sigClear w flagBip16 (by decide),
    hasFlagBit_sigClear w flagDERSignatures (by decide),
    hasFlagBit_sigClear w flagStrictMultiSig (by decide),
    hasFlagBit_sigClear w flagCheckLockTimeVerify (by decide),
    hasFlagBit_sigClear w flagCheckSequenceVerify (by decide),
    hasFlagBit_sigClear w flagWitness (by decide), hasFlagBit_sigClear w flagTaproot (by decide)]

end TxscriptEngine
end Perennial
