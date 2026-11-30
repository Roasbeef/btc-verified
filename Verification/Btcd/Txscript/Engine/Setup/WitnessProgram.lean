import Txscript.Engine.Setup.WitnessProgramV0
import Txscript.Engine.Setup.WitnessProgramOther
import Txscript.Engine.Setup.WitnessProgramTaproot

/-!
  # The whole `verifyWitnessProgram` method

  `wpVerifyWitnessProgram` combines the three case triples (witness version 0,
  `WitnessProgramV0.lean`; an unwrapped 32-byte version 1 program,
  `WitnessProgramTaproot.lean`; every other program,
  `WitnessProgramOther.lean`) into one triple for the fork's
  `Engine.verifyWitnessProgram(witness)` (`engine.go`, fork commit
  `520cb47`): from the fields it touches, the data stack, the input's own
  witness, the globals and the key path's inputs, it returns an error and
  leaves the engine as `witnessPost` of `goWitnessOutcome` says.
  `witnessOutcome_rule` restates `verifyWitnessProgram_of_outcome` for the
  outcome the triple names: with the key-path verdict of the spend `sc`, each
  outcome is the rule's `verifyWitnessProgram` under `flagsOf` of the flag
  word, for the witness, version and program the engine holds.

  The triple assumes the three DISCOURAGE policy bits it reads clear
  (`DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM`, `DISCOURAGE_OP_SUCCESS`,
  `DISCOURAGE_UPGRADABLE_TAPROOT_VERSION`), a recorded program, the script
  version `0`, no taproot context yet, a data stack and a witness of fewer
  than `2 ^ 31` items, a witness Go size below `2 ^ 31 - 50`, and the input's
  own witness at a non-negative index naming an input, with one spent output
  per input and `prevOuts` holding the signed input's spent output.

  Checked claims:
  * `wpVerifyWitnessProgram`: `VerifyWitnessProgramSpec` holds under the
    assumptions above.
  * `witnessOutcome_rule`: the outcome is the rule's `verifyWitnessProgram`
    in the sense of `verifyWitnessProgram_of_outcome`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptEngine.Sig TxscriptTaproot

namespace TxscriptEngine
namespace Setup
noncomputable section

/-- With the key-path verdict of the spend `sc` (its spent outputs,
transaction and index), the outcome `goWitnessOutcome` of the flag word,
version, program, P2SH bit, witness and stack is the rule's
`verifyWitnessProgram` under `flagsOf` of the flag word: a rejection is a
failure, a run is `runWitnessScript` under witness v0 or tapscript, every
other outcome is a success. -/
theorem witnessOutcome_rule (ops : Sig.SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses)
    (sc : _root_.BtcVerified.Script.SpendContext) (fl : BitVec 32) (v : Nat)
    (p : List UInt8) (b16 : Bool) (wit stack : List (List UInt8)) :
    match goWitnessOutcome (hasFlagBit fl flagTaproot) v p b16 wit stack
        (fun sig => keySpendVerdict ops sc.spentOutputs sc.tx sc.index
          (_root_.BtcVerified.Script.Taproot.annex? wit) p sig) with
    | .reject => ∃ e, _root_.BtcVerified.Script.verifyWitnessProgram (flagsOf fl) sc wit v p
        b16 = .error e
    | .run script st none =>
        _root_.BtcVerified.Script.verifyWitnessProgram (flagsOf fl) sc wit v p b16 =
          runWitnessScript (flagsOf fl) .witnessV0 (sc.signatureChecker none none) 0 script st
    | .run script st (some (annex, leaf, w)) =>
        ∃ h : _root_.BtcVerified.Hash256, h.bytes = leaf ∧
          _root_.BtcVerified.Script.verifyWitnessProgram (flagsOf fl) sc wit v p b16 =
            runWitnessScript (flagsOf fl) .tapscript (sc.signatureChecker annex (some h)) w
              script st
    | _ => _root_.BtcVerified.Script.verifyWitnessProgram (flagsOf fl) sc wit v p b16 = .ok () :=
  verifyWitnessProgram_of_outcome (flagsOf fl) sc wit stack v p b16 _
    (fun sig => keySpendVerdict_eq ops hP hS sc _ p sig)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [TypedPointsto (GF := GF) txscript.v2.TapscriptLeafVersion]
variable [IntoValTypedUnderlying (GF := GF) txscript.v2.TapscriptLeafVersion
  txscript.v2.TapscriptLeafVersion.underlying]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.ScriptHasOpSuccess [] txscript.v2.ScriptHasOpSuccess.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
variable [FuncUnfold txscript.v2.parseControlBlockFields []
  txscript.v2.parseControlBlockFields.impl]
variable [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
  txscript.v2.verifyTaprootLeafCommitmentFields.impl]
variable [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
variable [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
variable [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
variable [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
variable [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
  txscript.v2.IsPayToAnchorWitnessProgram.impl]

/-- **The `verifyWitnessProgram` triple.** With the three DISCOURAGE bits
the method reads clear, a recorded program, a data stack and a witness of
fewer than `2 ^ 31` items, a witness Go size below `2 ^ 31 - 50`, the input's
own witness `w` at a non-negative index naming the input, one spent output
per input and `prevOuts` holding the signed input's spent output,
`VerifyWitnessProgramSpec` holds: the method returns an error and leaves the
engine as `witnessPost` of `goWitnessOutcome` says. -/
theorem wpVerifyWitnessProgram (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcVerified.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcVerified.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcVerified.TxOut)
    (inp : _root_.BtcVerified.TxIn) (w : _root_.BtcVerified.WitnessStack)
    (hpolW : hasFlagBit fl flagDiscourageUpgradeableWitnessProgram = false)
    (hpolS : hasFlagBit fl flagDiscourageOpSuccess = false)
    (hpolV : hasFlagBit fl flagDiscourageUpgradeableTaprootVersion = false)
    (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31) (hwl : wit.length < 2 ^ 31)
    (hsize : goWitnessSize wit + 50 < 2 ^ 31)
    (hidx : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hw : tx.witnesses[(sint.Z idx).toNat]? = some w) (hwit : wit = w.val.map (·.val))
    (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z idx).toNat]? = some o →
      outs[(sint.Z idx).toNat]? = some (some o)) :
    VerifyWitnessProgramSpec T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc spent := by
  by_cases hv0 : wv = W64 0
  · exact wpVerifyWitnessProgram_v0 C T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal stack
      tbl stagL stagB tx idx po outs hc sigc spent hv0 hwp hstk hwl
  · by_cases htc : wv = W64 1 ∧ prog.length = 32 ∧ b16 = false
    · exact wpVerifyWitnessProgram_taproot C K T D TD W vm wsl wit wp prog wv fl b16 ss sl
        minimal stack tbl stagL stagB tx idx po outs hc sigc spent inp w htc.1 htc.2.1 htc.2.2
        hpolS hpolV hwp hstk hwl hsize hidx hinp hw hwit hspent hprev
    · exact wpVerifyWitnessProgram_other T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal
        stack tbl stagL stagB tx idx po outs hc sigc spent hv0 htc hpolW hwp hstk

end

end
end Setup
end TxscriptEngine
end Perennial
