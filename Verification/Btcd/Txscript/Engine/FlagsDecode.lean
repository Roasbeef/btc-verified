import Txscript.Engine.Flags
import BtcLean.Script.Interpreter.VerifyFlags
import BtcLean.Script.Spend.PolicyOff

/-!
  # btcd's flag word as the rule's flag set

  btcd's `ScriptFlags` (`txscript/engine.go`) numbers its bits differently
  from Bitcoin Core's `SCRIPT_VERIFY_*` (`src/script/interpreter.h`, v28.0):
  `ScriptBip16` is bit 0 in both, but `ScriptStrictMultiSig` (Core's
  NULLDUMMY, bit 4) is btcd's bit 1, and so on. The rule's flag set
  `VerifyFlags` names each flag by meaning, so the decoding here maps btcd's
  bits by meaning: `flagsOf` (`Flags.lean`) reads the seven consensus flags,
  `policyOf` the fourteen policy flags, each with `hasFlag`'s test.

  `standardVerifyFlags` is btcd's `txscript.StandardVerifyFlags`
  (`txscript/standard.go`, fork commit `53dda0b`): every bit but
  `ScriptVerifySigPushOnly`. The snapshot declares it opaque, so the word is
  written here from the source.

  Checked claims:
  * `policyOf_eq_none`: a flag word with every policy bit clear (`PolicyOff`)
    decodes to `PolicyFlags.none`.
  * `verifyFlagsOf_standard`: `standardVerifyFlags` decodes to every
    consensus flag on and every policy flag on except SIGPUSHONLY.
  * `verifyScriptWith_policyOf`: for a `PolicyOff` word, `verifyScriptWith`
    under the decoded policy is `verifyScript` (`verifyScriptWith_none`), so
    statements against `verifyScript` are statements against the full rule
    under the decoded flag word.
-/

namespace Perennial
namespace TxscriptEngine

open _root_.BtcLean.Script (PolicyFlags VerifyFlags)

/-- The policy flags a btcd flag word sets, each read by meaning with
`hasFlag`'s test. -/
def policyOf (w : BitVec 32) : PolicyFlags where
  strictEnc := hasFlagBit w flagStrictEncoding
  lowS := hasFlagBit w flagLowS
  sigPushOnly := hasFlagBit w flagSigPushOnly
  minimalData := hasFlagBit w flagMinimalData
  discourageUpgradableNops := hasFlagBit w flagDiscourageUpgradableNops
  cleanStack := hasFlagBit w flagCleanStack
  discourageUpgradableWitnessProgram := hasFlagBit w flagDiscourageUpgradeableWitnessProgram
  minimalIf := hasFlagBit w flagMinimalIf
  nullFail := hasFlagBit w flagNullFail
  witnessPubkeyType := hasFlagBit w flagWitnessPubKeyType
  constScriptcode := hasFlagBit w flagConstScriptCode
  discourageUpgradableTaprootVersion := hasFlagBit w flagDiscourageUpgradeableTaprootVersion
  discourageOpSuccess := hasFlagBit w flagDiscourageOpSuccess
  discourageUpgradablePubkeyType := hasFlagBit w flagDiscourageUpgradeablePubkeyType

/-- A btcd flag word as the rule's flag set: its consensus part `flagsOf`
and its policy part `policyOf`. -/
def verifyFlagsOf (w : BitVec 32) : VerifyFlags := ⟨flagsOf w, policyOf w⟩

/-- btcd's `txscript.StandardVerifyFlags` at fork commit `53dda0b`: the
twenty flags `ScriptBip16` through `ScriptVerifyConstScriptCode` other than
`ScriptVerifySigPushOnly` (`0x1ffbff`). -/
def standardVerifyFlags : BitVec 32 :=
  flagBip16 ||| flagDERSignatures ||| flagStrictEncoding ||| flagMinimalData |||
    flagStrictMultiSig ||| flagDiscourageUpgradableNops ||| flagCleanStack ||| flagNullFail |||
    flagCheckLockTimeVerify ||| flagCheckSequenceVerify ||| flagLowS ||| flagWitness |||
    flagDiscourageUpgradeableWitnessProgram ||| flagMinimalIf ||| flagWitnessPubKeyType |||
    flagTaproot ||| flagDiscourageUpgradeableTaprootVersion ||| flagDiscourageOpSuccess |||
    flagDiscourageUpgradeablePubkeyType ||| flagConstScriptCode

/-- `standardVerifyFlags` is the word `0x1ffbff`. -/
theorem standardVerifyFlags_eq : standardVerifyFlags = 0x1ffbff := by decide

/-- A flag word with every policy bit clear decodes to no policy flag. -/
theorem policyOf_eq_none {w : BitVec 32} (h : PolicyOff w) : policyOf w = PolicyFlags.none := by
  have e : ∀ f ∈ policyFlags, hasFlagBit w f = false := h
  simp only [policyFlags, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := e
  simp only [policyOf, PolicyFlags.none, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14]

/-- `standardVerifyFlags` decodes to every consensus flag on and every policy
flag on except SIGPUSHONLY. -/
theorem verifyFlagsOf_standard :
    verifyFlagsOf standardVerifyFlags =
      ⟨⟨true, true, true, true, true, true, true⟩,
        { PolicyFlags.all with sigPushOnly := false }⟩ := by
  rw [standardVerifyFlags_eq]
  decide

/-- For a flag word with every policy bit clear, the full rule under the
decoded flags is the consensus rule. -/
theorem verifyScriptWith_policyOf {w : BitVec 32} (h : PolicyOff w)
    (ctx : _root_.BtcLean.Script.SpendContext) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) :
    _root_.BtcLean.Script.verifyScriptWith (policyOf w) (flagsOf w) ctx scriptSig scriptPubKey
        witness =
      _root_.BtcLean.Script.verifyScript (flagsOf w) ctx scriptSig scriptPubKey witness := by
  rw [policyOf_eq_none h, _root_.BtcLean.Script.verifyScriptWith_none]

end TxscriptEngine
end Perennial
