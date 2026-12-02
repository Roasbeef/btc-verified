import Blockchain.Flags
import Blockchain.Struct

/-!
  # The block validator's flag word

  Since fork commit `cf9cc61`, `checkConnectBlock` computes the flags it
  passes to `checkBlockScripts` as `blockScriptFlags(enforceBIP0016,
  enforceDERSig, enforceCLTV, enforceCSV, enforceSegWit, taprootActive)`, a
  function of six booleans that sets `ScriptBip16`,
  `ScriptVerifyDERSignatures`, `ScriptVerifyCheckLockTimeVerify`,
  `ScriptVerifyCheckSequenceVerify`, `ScriptVerifyWitness` with
  `ScriptStrictMultiSig`, and `ScriptVerifyTaproot`, each under its boolean.
  `wpBlockScriptFlags` proves that it returns `blockFlagWord` of the six
  booleans. That word has no policy bit set (`policyOff_blockFlagWord`), has
  the consensus flags the booleans name (`flagsOf_blockFlagWord`), and sets
  the witness bit only with the P2SH bit when segwit enforcement implies
  BIP16 enforcement (`witness_bip16_blockFlagWord`).

  The last condition is a relation between two activation tests of
  `checkConnectBlock`: `enforceBIP0016` is `node.timestamp >=
  txscript.Bip16Activation.Unix()` (April 1, 2012) and `enforceSegWit` is the
  segwit deployment state of the parent. The code does not relate them;
  `Activation.lean` proves `enforceSegWit → enforceBIP0016` from the header
  rule, given two facts about the segwit deployment, and the block-level
  theorems of `ValidatorTx.lean` use it.

  Checked claims:
  * `wpBlockScriptFlags`: the statement above.
  * `blockFlagWord_mask`, `policyOff_blockFlagWord`, `flagsOf_blockFlagWord`,
    `witness_bip16_blockFlagWord`: the properties of the word above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptEngine

namespace BlockchainCheck

/-- The flag word `blockScriptFlags` returns for the six activation tests:
P2SH, DERSIG, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY, WITNESS with
STRICTMULTISIG, TAPROOT. -/
def blockFlagWord (bip16 derSig cltv csv segwit taproot : Bool) : BitVec 32 :=
  (if bip16 then flagBip16 else 0) ||| (if derSig then flagDERSignatures else 0) |||
    (if cltv then flagCheckLockTimeVerify else 0) |||
    (if csv then flagCheckSequenceVerify else 0) |||
    (if segwit then flagWitness ||| flagStrictMultiSig else 0) |||
    (if taproot then flagTaproot else 0)

/-- The block flag word has no bit outside `blockFlagMask`. -/
theorem blockFlagWord_mask (bip16 derSig cltv csv segwit taproot : Bool) :
    blockFlagWord bip16 derSig cltv csv segwit taproot &&& ~~~blockFlagMask = 0 := by
  cases bip16 <;> cases derSig <;> cases cltv <;> cases csv <;> cases segwit <;>
    cases taproot <;> decide

/-- The block flag word has every policy bit clear. -/
theorem policyOff_blockFlagWord (bip16 derSig cltv csv segwit taproot : Bool) :
    PolicyOff (blockFlagWord bip16 derSig cltv csv segwit taproot) :=
  policyOff_of_blockFlags (blockFlagWord_mask ..)

/-- The block flag word reads as the consensus flags the six tests name:
P2SH, DERSIG, NULLDUMMY with WITNESS, CHECKLOCKTIMEVERIFY,
CHECKSEQUENCEVERIFY, WITNESS and TAPROOT. -/
theorem flagsOf_blockFlagWord (bip16 derSig cltv csv segwit taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) =
      { p2sh := bip16, derSig := derSig, nullDummy := segwit, checkLockTimeVerify := cltv,
        checkSequenceVerify := csv, witness := segwit, taproot := taproot } := by
  cases bip16 <;> cases derSig <;> cases cltv <;> cases csv <;> cases segwit <;>
    cases taproot <;> decide

/-- When segwit enforcement implies BIP16 enforcement, the block flag word
sets the witness bit only with the P2SH bit. -/
theorem witness_bip16_blockFlagWord (bip16 derSig cltv csv segwit taproot : Bool)
    (h : segwit = true → bip16 = true) :
    hasFlagBit (blockFlagWord bip16 derSig cltv csv segwit taproot) flagWitness = true →
      hasFlagBit (blockFlagWord bip16 derSig cltv csv segwit taproot) flagBip16 = true := by
  cases bip16 <;> cases derSig <;> cases cltv <;> cases csv <;> cases segwit <;>
    cases taproot <;> simp at h <;> decide

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.ScriptFlags.TypeAssumptions]
variable [FuncUnfold blockchain.blockScriptFlags [] blockchain.blockScriptFlags.impl]

/-- `blockScriptFlags(bip16, derSig, cltv, csv, segwit, taproot)` returns
the word `blockFlagWord` of its six arguments. -/
theorem wpBlockScriptFlags (bip16 derSig cltv csv segwit taproot : Bool) :
    {{ (True : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions blockchain.blockScriptFlags []))
        (Val #bip16)) (Val #derSig)) (Val #cltv)) (Val #csv)) (Val #segwit)) (Val #taproot))
    {{ (w : w32), RET #w; ⌜w = blockFlagWord bip16 derSig cltv csv segwit taproot⌝ }} := by
  wp_start
  wp_auto
  cases bip16 <;> cases derSig <;> cases cltv <;> cases csv <;> cases segwit <;>
    cases taproot <;> (wp_auto; iapply HΦ; ipureintro; rfl)

end

end BlockchainCheck
end Perennial
