import BtcVerified.Script.Interpreter.Step

/-!
  # btcd's `ScriptFlags` word as the interpreter's consensus flags

  btcd passes the engine one `uint32` of flag bits (`ScriptFlags`,
  `engine.go:23-123`, fork commit f437783); `Engine.hasFlag(f)` is
  `vm.flags & f == f`. The Lean rule's `Flags` structure keeps only the seven
  consensus bits. This module fixes the correspondence once, as plain Lean,
  so every engine proof states its flag assumptions the same way.

  | btcd bit | value | Lean field / status |
  | --- | --- | --- |
  | `ScriptBip16` | `1` | `p2sh` |
  | `ScriptStrictMultiSig` | `2` | `nullDummy` (BIP147 NULLDUMMY) |
  | `ScriptDiscourageUpgradableNops` | `4` | policy |
  | `ScriptVerifyCheckLockTimeVerify` | `8` | `checkLockTimeVerify` |
  | `ScriptVerifyCheckSequenceVerify` | `16` | `checkSequenceVerify` |
  | `ScriptVerifyCleanStack` | `32` | policy |
  | `ScriptVerifyDERSignatures` | `64` | `derSig` |
  | `ScriptVerifyLowS` | `128` | policy |
  | `ScriptVerifyMinimalData` | `256` | policy |
  | `ScriptVerifyNullFail` | `512` | policy |
  | `ScriptVerifySigPushOnly` | `1024` | policy |
  | `ScriptVerifyStrictEncoding` | `2048` | policy |
  | `ScriptVerifyWitness` | `4096` | `witness` |
  | `ScriptVerifyDiscourageUpgradeableWitnessProgram` | `8192` | policy |
  | `ScriptVerifyMinimalIf` | `16384` | policy (witness v0; tapscript MINIMALIF is unconditional) |
  | `ScriptVerifyWitnessPubKeyType` | `32768` | policy |
  | `ScriptVerifyTaproot` | `65536` | `taproot` |
  | `ScriptVerifyDiscourageUpgradeableTaprootVersion` | `131072` | policy |
  | `ScriptVerifyDiscourageOpSuccess` | `262144` | policy |
  | `ScriptVerifyDiscourageUpgradeablePubkeyType` | `524288` | policy |
  | `ScriptVerifyConstScriptCode` | `1048576` | policy |

  `flagsOf` reads the seven consensus bits with exactly the test `hasFlag`
  computes (`hasFlagBit`), so a proof that follows a `hasFlag` call gets a
  Boolean it can compare with a `Flags` field by `rfl`. Bits above `2 ^ 20`
  name no flag; btcd never tests them and neither does `flagsOf`.

  Policy bits. The Lean rule models every policy flag as off. Each handler
  theorem that reaches a `hasFlag` test of a policy bit states what it
  assumes about that bit, through `PolicyOff` (all policy bits clear) or a
  single `hasFlagBit … = false` hypothesis; a handler that never tests a
  policy bit is proved for every flag word.

  Checked claims:
  * `flagsOf_p2sh` … `flagsOf_taproot`: each consensus field of `flagsOf w`
    is `hasFlagBit` of its btcd bit.
  * `PolicyOff.minimalData`, `PolicyOff.discourageUpgradableNops`,
    `PolicyOff.minimalIf`, `PolicyOff.constScriptCode`: the policy bits the
    handlers branch on are clear under `PolicyOff`.
-/

namespace Perennial
namespace TxscriptEngine

open _root_.BtcVerified.Script (Flags)

/-- btcd's `hasFlag` test `w & f == f`, as a Boolean. -/
def hasFlagBit (w f : BitVec 32) : Bool := decide (w &&& f = f)

/-- `ScriptBip16`. -/
abbrev flagBip16 : BitVec 32 := 1
/-- `ScriptStrictMultiSig` (BIP147 NULLDUMMY). -/
abbrev flagStrictMultiSig : BitVec 32 := 2
/-- `ScriptDiscourageUpgradableNops` (policy). -/
abbrev flagDiscourageUpgradableNops : BitVec 32 := 4
/-- `ScriptVerifyCheckLockTimeVerify` (BIP65). -/
abbrev flagCheckLockTimeVerify : BitVec 32 := 8
/-- `ScriptVerifyCheckSequenceVerify` (BIP112). -/
abbrev flagCheckSequenceVerify : BitVec 32 := 16
/-- `ScriptVerifyCleanStack` (policy). -/
abbrev flagCleanStack : BitVec 32 := 32
/-- `ScriptVerifyDERSignatures` (BIP66). -/
abbrev flagDERSignatures : BitVec 32 := 64
/-- `ScriptVerifyLowS` (policy). -/
abbrev flagLowS : BitVec 32 := 128
/-- `ScriptVerifyMinimalData` (policy). -/
abbrev flagMinimalData : BitVec 32 := 256
/-- `ScriptVerifyNullFail` (policy). -/
abbrev flagNullFail : BitVec 32 := 512
/-- `ScriptVerifySigPushOnly` (policy). -/
abbrev flagSigPushOnly : BitVec 32 := 1024
/-- `ScriptVerifyStrictEncoding` (policy). -/
abbrev flagStrictEncoding : BitVec 32 := 2048
/-- `ScriptVerifyWitness` (BIP141). -/
abbrev flagWitness : BitVec 32 := 4096
/-- `ScriptVerifyDiscourageUpgradeableWitnessProgram` (policy). -/
abbrev flagDiscourageUpgradeableWitnessProgram : BitVec 32 := 8192
/-- `ScriptVerifyMinimalIf` (policy for witness v0). -/
abbrev flagMinimalIf : BitVec 32 := 16384
/-- `ScriptVerifyWitnessPubKeyType` (policy). -/
abbrev flagWitnessPubKeyType : BitVec 32 := 32768
/-- `ScriptVerifyTaproot` (BIP341/342). -/
abbrev flagTaproot : BitVec 32 := 65536
/-- `ScriptVerifyDiscourageUpgradeableTaprootVersion` (policy). -/
abbrev flagDiscourageUpgradeableTaprootVersion : BitVec 32 := 131072
/-- `ScriptVerifyDiscourageOpSuccess` (policy). -/
abbrev flagDiscourageOpSuccess : BitVec 32 := 262144
/-- `ScriptVerifyDiscourageUpgradeablePubkeyType` (policy). -/
abbrev flagDiscourageUpgradeablePubkeyType : BitVec 32 := 524288
/-- `ScriptVerifyConstScriptCode` (policy). -/
abbrev flagConstScriptCode : BitVec 32 := 1048576

/-- The consensus flags a btcd flag word sets, each read with `hasFlag`'s
test. -/
def flagsOf (w : BitVec 32) : Flags where
  p2sh := hasFlagBit w flagBip16
  derSig := hasFlagBit w flagDERSignatures
  nullDummy := hasFlagBit w flagStrictMultiSig
  checkLockTimeVerify := hasFlagBit w flagCheckLockTimeVerify
  checkSequenceVerify := hasFlagBit w flagCheckSequenceVerify
  witness := hasFlagBit w flagWitness
  taproot := hasFlagBit w flagTaproot

/-- `flagsOf` reads BIP16 from `ScriptBip16`. -/
theorem flagsOf_p2sh (w : BitVec 32) : (flagsOf w).p2sh = hasFlagBit w flagBip16 := rfl
/-- `flagsOf` reads BIP66 from `ScriptVerifyDERSignatures`. -/
theorem flagsOf_derSig (w : BitVec 32) :
    (flagsOf w).derSig = hasFlagBit w flagDERSignatures := rfl
/-- `flagsOf` reads BIP147 from `ScriptStrictMultiSig`. -/
theorem flagsOf_nullDummy (w : BitVec 32) :
    (flagsOf w).nullDummy = hasFlagBit w flagStrictMultiSig := rfl
/-- `flagsOf` reads BIP65 from `ScriptVerifyCheckLockTimeVerify`. -/
theorem flagsOf_checkLockTimeVerify (w : BitVec 32) :
    (flagsOf w).checkLockTimeVerify = hasFlagBit w flagCheckLockTimeVerify := rfl
/-- `flagsOf` reads BIP112 from `ScriptVerifyCheckSequenceVerify`. -/
theorem flagsOf_checkSequenceVerify (w : BitVec 32) :
    (flagsOf w).checkSequenceVerify = hasFlagBit w flagCheckSequenceVerify := rfl
/-- `flagsOf` reads BIP141 from `ScriptVerifyWitness`. -/
theorem flagsOf_witness (w : BitVec 32) :
    (flagsOf w).witness = hasFlagBit w flagWitness := rfl
/-- `flagsOf` reads BIP341 from `ScriptVerifyTaproot`. -/
theorem flagsOf_taproot (w : BitVec 32) :
    (flagsOf w).taproot = hasFlagBit w flagTaproot := rfl

/-- The fourteen btcd policy bits. -/
def policyFlags : List (BitVec 32) :=
  [flagDiscourageUpgradableNops, flagCleanStack, flagLowS, flagMinimalData, flagNullFail,
    flagSigPushOnly, flagStrictEncoding, flagDiscourageUpgradeableWitnessProgram, flagMinimalIf,
    flagWitnessPubKeyType, flagDiscourageUpgradeableTaprootVersion, flagDiscourageOpSuccess,
    flagDiscourageUpgradeablePubkeyType, flagConstScriptCode]

/-- Every policy bit of the flag word is clear: the configuration the Lean
rule models. -/
def PolicyOff (w : BitVec 32) : Prop := ∀ f ∈ policyFlags, hasFlagBit w f = false

/-- Under `PolicyOff`, `ScriptVerifyMinimalData` is clear. -/
theorem PolicyOff.minimalData {w : BitVec 32} (h : PolicyOff w) :
    hasFlagBit w flagMinimalData = false := h _ (by decide)

/-- Under `PolicyOff`, `ScriptDiscourageUpgradableNops` is clear. -/
theorem PolicyOff.discourageUpgradableNops {w : BitVec 32} (h : PolicyOff w) :
    hasFlagBit w flagDiscourageUpgradableNops = false := h _ (by decide)

/-- Under `PolicyOff`, `ScriptVerifyMinimalIf` is clear. -/
theorem PolicyOff.minimalIf {w : BitVec 32} (h : PolicyOff w) :
    hasFlagBit w flagMinimalIf = false := h _ (by decide)

/-- Under `PolicyOff`, `ScriptVerifyConstScriptCode` is clear. -/
theorem PolicyOff.constScriptCode {w : BitVec 32} (h : PolicyOff w) :
    hasFlagBit w flagConstScriptCode = false := h _ (by decide)

end TxscriptEngine
end Perennial
