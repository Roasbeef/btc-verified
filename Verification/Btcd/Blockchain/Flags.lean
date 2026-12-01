import Txscript.Engine.Flags

/-!
  # The block validator's flag words satisfy `PolicyOff`

  `checkConnectBlock` (fork `blockchain/validate.go`) builds the flag word
  for `checkBlockScripts` by or-ing, each under its own activation test,
  `ScriptBip16`, `ScriptVerifyDERSignatures`,
  `ScriptVerifyCheckLockTimeVerify`, `ScriptVerifyCheckSequenceVerify`,
  `ScriptVerifyWitness` together with `ScriptStrictMultiSig`, and
  `ScriptVerifyTaproot`, starting from zero. Every such word has no bit
  outside `blockFlagMask`, and every word with no bit outside the mask has
  the fourteen policy bits clear (`PolicyOff`), the flag condition of the
  per-input theorem. The other flag condition, the witness bit only with
  the P2SH bit, depends on the two activation tests (`enforceBIP0016` reads
  the block's timestamp, `enforceSegWit` the deployment state) and is not
  proved here.

  The mempool and the block template generator call
  `ValidateTransactionScripts` with `txscript.StandardVerifyFlags`, which
  sets policy bits; neither `PolicyOff` nor `PolicyOffMinimal` holds of it.

  Checked claims:
  * `hasFlagBit_eq_false_of_outside`: a non-zero bit outside a mask is clear
    in a word with no bit outside it.
  * `policyOff_of_blockFlags`: a flag word with no bit outside
    `blockFlagMask` satisfies `PolicyOff`.
-/

namespace Perennial
namespace BlockchainCheck
open TxscriptEngine

/-- The bits `checkConnectBlock` may set: P2SH, DERSIG, CHECKLOCKTIMEVERIFY,
CHECKSEQUENCEVERIFY, WITNESS, STRICTMULTISIG (NULLDUMMY) and TAPROOT. -/
abbrev blockFlagMask : BitVec 32 :=
  flagBip16 ||| flagDERSignatures ||| flagCheckLockTimeVerify ||| flagCheckSequenceVerify |||
    flagWitness ||| flagStrictMultiSig ||| flagTaproot

/-- A non-zero bit set outside the mask `k` is not set in a word with no bit
outside `k`. -/
theorem hasFlagBit_eq_false_of_outside {w k f : BitVec 32} (h : w &&& ~~~k = 0)
    (hf : f &&& ~~~k = f) (hf0 : f ≠ 0) : hasFlagBit w f = false := by
  simp only [hasFlagBit, decide_eq_false_iff_not]
  intro hwf
  apply hf0
  calc f = w &&& f := hwf.symm
    _ = w &&& (f &&& ~~~k) := by rw [hf]
    _ = (w &&& ~~~k) &&& f := by
      rw [← BitVec.and_assoc, BitVec.and_assoc w, BitVec.and_comm f, ← BitVec.and_assoc]
    _ = 0 := by rw [h]; simp

/-- A flag word with no bit outside `blockFlagMask` has every policy bit
clear. -/
theorem policyOff_of_blockFlags {w : BitVec 32} (h : w &&& ~~~blockFlagMask = 0) :
    PolicyOff w := by
  intro f hf
  simp only [policyFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> exact hasFlagBit_eq_false_of_outside h (by decide) (by decide)

end BlockchainCheck
end Perennial
