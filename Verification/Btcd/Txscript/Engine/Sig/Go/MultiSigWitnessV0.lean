import Txscript.Engine.Sig.Go.MultiSigLegacy
import Txscript.Engine.Sig.Go.VerifySegwitV0
import Txscript.Engine.Sig.EncodingMinimal

/-!
  # `opcodeCheckMultiSig` in a witness v0 script returns the Go-order model

  `wpOpcodeCheckMultiSigWitnessV0_any`: with a version 0 witness program and
  no taproot context, under `PolicyOffMinimal`, the translated
  `opcodeCheckMultiSig` (`opcode.go`, commit `9c971df`) on a data stack
  holding `s.stack` and an operation count `s.opCount` returns nil exactly
  when the Go-order model `Sig.checkMultiSig ops (witnessV0Env m v) s`
  succeeds, and then the data stack and `numOps` hold the model's
  (`MultiSigPost`); otherwise a non-nil error. The one exception is the
  script error `ErrMissingPrevOut` (code `82`), returned with no hash cache
  when `newTxSigHashes` finds a previous output it reads unresolved. `ops` is
  any instantiation whose ECDSA fields are the Lean functions the Go calls
  compute: the contracts' parses, `Ecdsa.verifyEncoded false`, and the
  BIP143 sighash of the represented transaction at the engine's input index
  and input amount.

  The proof follows `wpOpcodeCheckMultiSigLegacy` (`MultiSigLegacy.lean`)
  statement by statement, with the same loop invariants for the key and
  signature pops and the key walk. Two places differ:

  * `vm.isWitnessVersionActive(0)` holds, so the signature-removal loop is
    skipped and the key walk runs over `vm.subScript()` itself;
  * in each round that reaches the sighash, the handler takes `vm.hashCache`
    when it is set and builds a cache with `newTxSigHashes(&vm.tx,
    vm.prevOuts)` otherwise (`wpNewTxSigHashes_entries`). A `nil` result
    returns `ErrMissingPrevOut` from inside the key walk: the branch is
    joined on either the cache or that return, and the return case leaves
    the loop through the handler's postcondition. Otherwise the cache
    satisfies `ownTxSigHashes` of the represented transaction and spent
    outputs, which gives the BIP143 midstate (`ownTxSigHashes_sigHashesV0`).
    It then calls `calcWitnessSignatureHashRaw`
    (`wpCalcWitnessSignatureHashRaw`), which returns `nil` and the Lean
    `witnessV0` digest of `witnessScriptCode` of the script code for an index
    naming an input.

  The triple assumes, besides what the legacy triple assumes:
  * the hash cache is `nil` or built for the represented transaction and
    spent outputs (`ownHashCache`), and with no cache the previous-output
    entries are one per input and agree with the spent outputs where they
    resolve; they need not be resolved;
  * some input counts as version 0 (`hasV0Inputs`);
  * the script code `vm.subScript()` is not a P2WPKH program, so that
    `witnessScriptCode` leaves it unchanged.

  `wpOpcodeCheckMultiSigWitnessV0` is the corollary under `PolicyOff` for
  fully resolved previous outputs when the cache is `nil`
  (`buildsCache_of_allPrevOuts`), where only the model's outcome remains.

  Checked claims:
  * `wpOpcodeCheckMultiSigWitnessV0_any`, `wpOpcodeCheckMultiSigWitnessV0`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts wpECDSASignatureParses)
open TxscriptSighash (ownPrevOuts allPrevOuts ownTxSigHashes hasV0Inputs isP2WPKHProgram
  witnessScriptCode SighashContracts)
open _root_.BtcLean.Script (ExecState)

namespace TxscriptEngine
namespace Sig

/-- The `SigEnv` of a witness v0 script: a witness program, an active version
0 program, no taproot context. -/
def witnessV0Env (m : EngineMode) (v : SigView) : SigEnv :=
  ⟨m.flags, m.dstackMinimal, false, true, false, toU8 v.scriptBytes⟩


section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
variable [FuncUnfold scriptcrypto.ECDSAVerify [] scriptcrypto.ECDSAVerify.impl]
variable [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.parsedSigInfo.TypeAssumptions] [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
  txscript.v2.calcWitnessSignatureHashRaw.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

attribute [-instance] go.SliceSemantics.composite_literal_slice


-- The handler is one Go function with four loops, proved in one Iris proof.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- **`opcodeCheckMultiSig` in a witness v0 script, with previous outputs that
may be unresolved.** With no taproot context and a version 0 witness program,
under `PolicyOffMinimal`, with the last code separator inside the running
script and the script code from it on not a P2WPKH program, an input index
naming an input, a hash cache that is `nil` or built for the represented
transaction and spent outputs (one per input, some counting as version 0),
previous-output entries that, when the cache is `nil`, are one per input and
agree with the spent outputs where resolved, an operation count below `2 ^ 62`
and a small data stack, `opcodeCheckMultiSig` returns the Go-order model's
outcome `checkMultiSig ops (witnessV0Env m v) s` on the data stack and
`numOps` (`MultiSigPost`), or, with no hash cache and a previous output
`newTxSigHashes` reads unresolved, the script error `ErrMissingPrevOut` with
some data stack and operation count; it leaves the mode and `lastCodeSep`
unchanged (module header). -/
theorem wpOpcodeCheckMultiSigWitnessV0_any
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (lcs nops : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram ≠ slice.nil)
    (hwv : m.witnessVersion = W64 0)
    (hpol : PolicyOffMinimal m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hp2wpkh : isP2WPKHProgram (v.scriptBytes.drop (SigEnv.lastCodeSep s)) = false)
    (hnops : sint.Z nops = (s.opCount : Int)) (hopc : s.opCount < 2 ^ 62)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (outs : List (Option _root_.BtcLean.TxOut))
    (hent : v.hashCache = null → outs.length = tx.body.inputs.val.length ∧
      ∀ (i : Nat) (o : _root_.BtcLean.TxOut), outs[i]? = some (some o) → spent[i]? = some o)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0in : hasV0Inputs tx.body spent = true)
    (hsmall : s.stack.length < 2 ^ 30)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hW : ∀ code ht, ops.witnessV0Sighash code ht =
      some (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
        (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"numOps" vm ↦ nops ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        ownPrevOuts v.prevOuts outs ∗ ownHashCache v.hashCache tx spent ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckMultiSig [])) (Val #opp))
        (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        (MultiSigPost vm m (checkMultiSig ops (witnessV0Env m v) s) err ∨
          (⌜v.hashCache = null ∧ ¬ TxscriptSighash.SigHashesBuildable tx.body spent outs ∧
              ∃ d, err = interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d)⌝ ∗
            (∃ st, ownDStack vm m st) ∗ ∃ n, ownNumOps vm n)) }} := by
  wp_start as ⟨Hm, Hd, Hlcs, Hn, #Hview, Hscripts, #Htx, #Hprev, #Hcache, #Hg⟩
  icases ownMode_sigFields vm m $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  unfold ownSigView
  icases Hview with ⟨#HtxIdx, #Hamt, #Hpo, #Hsc, #Hhc, #HsList, #Hscript, %Hget, -⟩
  obtain ⟨st, alt, conds, opc, opos, csep, wt⟩ := s
  simp only at hsmall hlcs hlcs2 hnops hopc hp2wpkh ⊢
  wp_auto
  rw [htap]
  wp_auto
  wp_apply wpPopInt (dstackRef vm) m.dstackMinimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %n %err Hpost
  have hn0 : 0 ≤ sint.Z nops := by omega
  generalize hR : checkMultiSig ops (witnessV0Env m v) _ = R
  unfold checkMultiSig at hR
  simp only [witnessV0Env, Bool.false_eq_true, Bool.not_true, ↓reduceIte, popInt,
    popByteArray, bind, Except.bind] at hR
  rcases st with _ | ⟨top, tail⟩
  · -- An empty stack.
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error [] nops ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _) hn0)
    iframe
    iExactEq Hd; rfl
  simp only [List.map_cons, TxscriptCrypto.toU8_ofU8]
  icases Hpost with ⟨%Hres, Hd⟩
  simp only at hR
  cases hread : _root_.BtcLean.Script.ScriptNum.read m.dstackMinimal 4 top with
  | none =>
    rw [hread] at Hres hR
    obtain ⟨rfl, Herr⟩ := Hres
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ nops ⟨_, hR.symm⟩ Herr hn0)
    iframe
  | some k =>
  rw [hread] at Hres hR
  obtain ⟨rfl, Hk⟩ := Hres
  have hk := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hread
  simp only [clampInt32_of_abs_lt (by simpa using hk)] at hR
  wp_auto
  wp_apply wpPtrInt32 numKeys_ptr n $$ [$numKeys] as %r ⟨numKeys, %Hr⟩
  have hrk : sint.Z r = k := by rw [Hr, Hk]; simp at hk; rw [abs_lt] at hk; omega
  have hk' : -2 ^ 31 < k ∧ k < 2 ^ 31 := by simp at hk; rw [abs_lt] at hk; omega
  have hkZ : sint.Z (W64 k) = k := by word
  rw [hrk]
  wp_if_destruct
  · -- A negative key count.
    have hneg : k < 0 := by rw [hkZ] at Hif; simpa using Hif
    simp only [hneg, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidPubKeyCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ nops ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _) hn0)
    iframe
  have hpos : ¬ k < 0 := by rw [hkZ] at Hif; simpa using Hif
  simp only [hpos, ↓reduceIte] at hR
  wp_if_destruct
  · -- Too many keys.
    have hbig : k > 20 := by rw [hkZ, show sint.Z (W64 20) = 20 from rfl] at Hif; exact Hif
    simp only [hbig, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidPubKeyCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ nops ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _) hn0)
    iframe
  have hsm : ¬ k > 20 := by
    rw [hkZ, show sint.Z (W64 20) = 20 from rfl] at Hif; simpa using Hif
  simp only [hsm, ↓reduceIte] at hR
  have hops : sint.Z (nops + W64 k) = (opc : Int) + k := by
    rw [← hkZ, ← hnops]; word
  wp_if_destruct
  · -- Too many operations.
    have hbig : opc + k.toNat > 201 := by
      have := Hif; rw [hops, show sint.Z (W64 201) = 201 from rfl] at this; omega
    simp only [hbig, ↓reduceIte] at hR
    rw [show txscript.v2.errStrMaxOps = #(go!"exceeded max operation limit of 201") from rfl]
    wp_auto
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  have hsm2 : ¬ opc + k.toNat > 201 := by
    have := Hif; rw [hops, show sint.Z (W64 201) = 201 from rfl] at this; omega
  simp only [hsm2, ↓reduceIte, popN_eq] at hR
  have l0 : sint.Z (W64 0) = 0 := rfl
  wp_apply wp_slice_make3 (V := GoSlice) (W64 0) (W64 k) (by rw [hkZ, l0]; omega)
    as %ksl0 ⟨Hks0, Hcap0, -⟩
  rw [List.replicate_zero]
  ihave Hk0 := ownKeys_nil (GF := GF)
  -- The key loop: `j` keys popped into `slots`.
  ihave IH : iprop(∃ (iw : w64) (j : Nat) (ksl : GoSlice) (slots : List GoSlice),
      "i" ∷ i_ptr ↦ iw ∗ "pubKeys" ∷ pubKeys_ptr ↦ ksl ∗
      "Hks" ∷ ksl ↦* slots ∗ "Hcap" ∷ ownSliceCap GoSlice ksl (DFrac.own 1) ∗
      "Hd" ∷ ownStack (dstackRef vm) m.dstackMinimal ((tail.drop j).map ofU8) ∗
      "#Hkeys" ∷ ownKeys slots (tail.take j) ∗
      "%Hj" ∷ ⌜sint.Z iw = j ∧ (j : Int) ≤ k ∧ j ≤ tail.length⌝)
    $$ [i pubKeys Hks0 Hcap0 Hd Hk0]
  · iexists (W64 0), 0, ksl0, []
    simp only [List.drop_zero, List.take_zero]
    iframe
    isplitl [Hk0]
    · iexact Hk0
    · ipureintro; omega
  wp_for IH
  wp_if_destruct
  · have hjk : (j : Int) < k := by rw [hkZ, Hj.1] at Hif; exact Hif
    wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal ((tail.drop j).map ofU8)
      (by simp only [List.length_map, List.length_drop]; simp at hsmall; omega) $$ [$Hd]
      as %so %err2 Hpost
    cases hdrop : tail.drop j with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Hpost, Hd⟩
      obtain ⟨rfl, rfl⟩ := Hpost
      simp only [stackError]
      wp_auto
      wp_for_post
      have hlen : tail.length ≤ j := List.drop_eq_nil_iff.mp hdrop
      have hno : ¬ k.toNat ≤ tail.length := by omega
      simp only [hno, ↓reduceIte] at hR
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      ileft
      iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe
      iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨%Herr, #Hso, Hd⟩
      subst Herr
      wp_auto
      wp_apply wp_slice_literal [so]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      wp_auto
      wp_apply wp_slice_append (V := GoSlice) (t := go.byte.SliceType) ksl slots _ [so]
        (DFrac.own 1) $$ [$Hks $Hcap $Hsingle] as %grown ⟨Hgrown, Hcap, -⟩
      wp_for_post
      iframe
      have hjl : j < tail.length := by
        by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
      have htake : tail.take (j + 1) = tail.take j ++ [x] := by
        rw [List.take_add_one, ← List.head?_drop, hdrop]; rfl
      have hrest : tail.drop (j + 1) = rest := by
        rw [← List.drop_drop, hdrop]; rfl
      iexists iw + W64 1, j + 1, grown, slots ++ [so]
      rw [htake, hrest]
      iframe
      isplitr
      · iapply ownKeys_snoc; isplitr; iexact Hkeys; iexact Hso
      · ipureintro
        have : sint.Z (iw + W64 1) = sint.Z iw + 1 := by
          rw [Hj.1]; have := hsmall; simp at this; word
        omega
  -- The key loop ends after `k` keys.
  have hjk : j = k.toNat := by rw [hkZ, Hj.1] at Hif; omega
  subst hjk
  have hkl : k.toNat ≤ tail.length := Hj.2.2
  simp only [hkl, ↓reduceIte] at hR
  wp_apply wpPopInt (dstackRef vm) m.dstackMinimal ((tail.drop k.toNat).map ofU8)
    (by simp only [List.length_map, List.length_drop]; simp at hsmall; omega) $$ [$Hd]
    as %n2 %err3 Hpost
  cases hd1 : tail.drop k.toNat with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    simp only [hd1] at hR
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
    iExactEq Hd; rfl
  | cons sc tail2 =>
  simp only [List.map_cons, TxscriptCrypto.toU8_ofU8]
  icases Hpost with ⟨%Hres, Hd⟩
  simp only [hd1] at hR
  cases hread2 : _root_.BtcLean.Script.ScriptNum.read m.dstackMinimal 4 sc with
  | none =>
    rw [hread2] at Hres hR
    obtain ⟨rfl, Herr⟩ := Hres
    cases err3
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ Herr (by rw [hops]; omega))
    iframe
  | some ms =>
  rw [hread2] at Hres hR
  obtain ⟨rfl, Hms⟩ := Hres
  have hm := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hread2
  simp only [clampInt32_of_abs_lt (by simpa using hm)] at hR
  wp_auto
  wp_apply wpPtrInt32 numSigs_ptr n2 $$ [$numSigs] as %r2 ⟨numSigs, %Hr2⟩
  have hm' : -2 ^ 31 < ms ∧ ms < 2 ^ 31 := by simp at hm; rw [abs_lt] at hm; omega
  have hrm : sint.Z r2 = ms := by rw [Hr2, Hms]; omega
  have hmZ : sint.Z (W64 ms) = ms := by word
  rw [hrm]
  wp_if_destruct
  · -- A negative signature count.
    have hneg : ms < 0 := by rw [hmZ] at Hif; simpa using Hif
    simp only [hneg, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidSignatureCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  have hmpos : ¬ ms < 0 := by rw [hmZ] at Hif; simpa using Hif
  simp only [hmpos, ↓reduceIte] at hR
  wp_if_destruct
  · -- More signatures than keys.
    have hbig : ms > k := by rw [hmZ, hkZ] at Hif; exact Hif
    simp only [hbig, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidSignatureCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  have hmk : ¬ ms > k := by rw [hmZ, hkZ] at Hif; simpa using Hif
  simp only [hmk, ↓reduceIte] at hR
  have htl2 : tail2.length < 2 ^ 30 := by
    have := congrArg List.length hd1; simp at this hsmall; omega
  wp_apply wp_slice_make3 (V := Loc) (W64 0) (W64 ms) (by rw [hmZ, l0]; omega)
    as %ssl0 ⟨Hss0, Hscap0, -⟩
  rw [List.replicate_zero]
  ihave Hi0 := ownInfos_nil (GF := GF)
  -- The signature loop: `j` signatures popped into fresh infos.
  ihave IH : iprop(∃ (iw : w64) (j : Nat) (ssl : GoSlice) (ptrs : List Loc),
      "i" ∷ i_ptr ↦ iw ∗ "signatures" ∷ signatures_ptr ↦ ssl ∗
      "Hss" ∷ ssl ↦* ptrs ∗ "Hscap" ∷ ownSliceCap Loc ssl (DFrac.own 1) ∗
      "Hd" ∷ ownStack (dstackRef vm) m.dstackMinimal ((tail2.drop j).map ofU8) ∗
      "Hinfos" ∷ ownInfos ptrs ((tail2.take j).map ParsedSigInfo.fresh) ∗
      "%Hj" ∷ ⌜sint.Z iw = j ∧ (j : Int) ≤ ms ∧ j ≤ tail2.length⌝)
    $$ [i signatures Hss0 Hscap0 Hd Hi0]
  · iexists (W64 0), 0, ssl0, []
    simp only [List.drop_zero, List.take_zero, List.map_nil]
    iframe
    isplitl [Hi0]
    · iexact Hi0
    · ipureintro; omega
  wp_for IH
  wp_if_destruct
  · have hjm : (j : Int) < ms := by have h := Hif; rw [hmZ, Hj.1] at h; simpa using h
    wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal ((tail2.drop j).map ofU8)
      (by simp only [List.length_map, List.length_drop]; omega) $$ [$Hd]
      as %so %err2 Hpost
    cases hdrop : tail2.drop j with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Hpost, Hd⟩
      obtain ⟨rfl, rfl⟩ := Hpost
      simp only [stackError]
      wp_auto
      wp_for_post
      have hlen : tail2.length ≤ j := List.drop_eq_nil_iff.mp hdrop
      have hno : ¬ ms.toNat ≤ tail2.length := by omega
      simp only [hno, ↓reduceIte] at hR
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      ileft
      iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe
      iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨%Herr, #Hso, Hd⟩
      subst Herr
      wp_auto
      wp_apply wp_slice_literal [«$r0_ptr»]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      wp_auto
      wp_apply wp_slice_append (V := Loc) (t := txscript.v2.parsedSigInfo.ty.PointerType) ssl
        ptrs _ [«$r0_ptr»] (DFrac.own 1) $$ [$Hss $Hscap $Hsingle]
        as %grown ⟨Hgrown, Hscap, -⟩
      wp_for_post
      iframe
      have hjl : j < tail2.length := by
        by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
      have htake : tail2.take (j + 1) = tail2.take j ++ [x] := by
        rw [List.take_add_one, ← List.head?_drop, hdrop]; rfl
      have hrest : tail2.drop (j + 1) = rest := by
        rw [← List.drop_drop, hdrop]; rfl
      iexists iw + W64 1, j + 1, grown, ptrs ++ [«$r0_ptr»]
      rw [htake, hrest]
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe
      isplitl [Hinfos «$r0»]
      · iapply ownInfos_snoc
        isplitl [Hinfos]
        · iexact Hinfos
        unfold ownInfo
        iexists so
        simp only [ParsedSigInfo.fresh]
        iframe
        iexact Hso
      · ipureintro
        have : sint.Z (iw + W64 1) = sint.Z iw + 1 := by rw [Hj.1]; word
        omega
  -- The signature loop ends after `ms` signatures.
  have hjm : j = ms.toNat := by
    have h := Hif; rw [hmZ, Hj.1] at h; simp at h; omega
  subst hjm
  have hml : ms.toNat ≤ tail2.length := Hj.2.2
  simp only [hml, ↓reduceIte] at hR
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal ((tail2.drop ms.toNat).map ofU8)
    (by simp only [List.length_map, List.length_drop]; omega) $$ [$Hd] as %dsl %err4 Hpost
  cases hd2 : tail2.drop ms.toNat with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    simp only [hd2] at hR
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
    iExactEq Hd; rfl
  | cons dummy rest =>
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hdummy, Hd⟩
  subst Herr
  simp only [hd2] at hR
  ihave %Hdlen := ownSlice_len $$ Hdummy
  wp_auto
  simp only [txscript.v2.ScriptStrictMultiSig]
  wp_apply wpHasFlag vm m.flags (W32 2) $$ [$Hf] as Hf
  have hsmf : SigEnv.hasFlag (witnessV0Env m v) flagStrictMultiSig =
      hasFlagBit m.flags (W32 2) := rfl
  simp only [witnessV0Env] at hsmf
  rw [hsmf] at hR
  have hdl := sliceLen_Z Hdlen
  simp only [TxscriptCrypto.ofU8, List.length_map] at hdl
  by_cases hchk : (hasFlagBit m.flags (W32 2) && dummy.length != 0) = true
  · -- NULLDUMMY with a non-empty dummy element.
    simp only [hchk, ↓reduceIte] at hR
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rw [hchk.1]
    have hnz : dsl.len ≠ W64 0 := by
      intro h; rw [h] at hdl; exact hchk.2 (by simp at hdl; omega)
    wp_auto
    rw [decide_eq_false hnz]
    wp_auto
    simp only [txscript.v2.ErrSigNullDummy]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hR
  -- Both flag values reach the same continuation `?cont`.
  cases hb : hasFlagBit m.flags (W32 2)
  on_goal 2 => (
    have hz : dsl.len = W64 0 := by
      have : dummy = [] := by simp at hchk; exact hchk hb
      rw [w64_eq_iff_sint, hdl, this]; rfl
    wp_auto
    rw [decide_eq_true hz]
    wp_auto
    clear hb hz)
  on_goal 1 => (wp_auto; clear hb)
  merge_two_goals
  have hlcs' : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ (v.scriptBytes.length : Int) := by omega
  wp_apply wpSubScript vm v.scripts v.scriptList m.scriptIdx v.script v.scriptBytes lcs hsi Hget
    hlcs' $$ [Hscripts Hsi Hlcs] as %sub ⟨#Hsub, Hscripts, Hsi, Hlcs⟩
  on_goal 1 => (iframe; isplitr; iexact HsList; iexact Hscript)
  wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion (W64 0) $$ [$Hwp $Hwv]
    as ⟨Hwp, Hwv⟩
  have env_v0 : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = true := by
    simp [hprog, hwv]
  rw [env_v0]
  wp_auto
  -- No signature is removed in a witness v0 script.
  ihave ⟨%Hssl, Hss⟩ := ownSlice_len_keep ssl _ ptrs $$ Hss
  ihave ⟨%Hil, Hinfos⟩ := ownInfos_length ptrs _ $$ Hinfos
  simp only [List.length_map, List.length_take, hml, min_eq_left] at Hil
  have hsl : sint.Z ssl.len = (ms.toNat : Int) := by rw [sliceLen_Z Hssl, Hil]
  have hsubEq : SigEnv.subScript (witnessV0Env m v)
      ⟨rest, alt, conds, opc + k.toNat, opos, csep, wt⟩ =
      toU8 (v.scriptBytes.drop (sint.Z lcs).toNat) := by
    simp only [SigEnv.subScript, witnessV0Env, TxscriptCrypto.toU8, List.map_drop]
    congr 1; rw [hlcs]; simp [SigEnv.lastCodeSep]
  simp only [witnessV0Env] at hsubEq
  rw [hsubEq] at hR
  set code := toU8 (v.scriptBytes.drop (sint.Z lcs).toNat) with hcode
  have hwcode : witnessScriptCode (v.scriptBytes.drop (sint.Z lcs).toNat) = code := by
    have hp : isP2WPKHProgram (v.scriptBytes.drop (sint.Z lcs).toNat) = false := by
      rw [hlcs]; simpa using hp2wpkh
    rw [witnessScriptCode, hp]
    rfl
  set M0 := multiSigLoop ops (witnessV0Env m v) code (tail.take k.toNat)
    ((tail2.take ms.toNat).map ParsedSigInfo.fresh) 0 ms.toNat (k.toNat + 1) with hM0
  simp only [witnessV0Env] at hM0
  rw [← hM0] at hR
  have hk1 : sint.Z (W64 k + W64 1) = k + 1 := by
    rw [sint_succ _ ⟨by omega, by omega⟩, hkZ]
  -- The key walk: `t` keys tried, signature `si` next, `ns` signatures left.
  ihave IH : iprop(∃ (t si ns : Nat) (pw npw sw nsw : w64) (infos : List ParsedSigInfo),
      "pubKeyIdx" ∷ pubKeyIdx_ptr ↦ pw ∗ "numPubKeys" ∷ numPubKeys_ptr ↦ npw ∗
      "signatureIdx" ∷ signatureIdx_ptr ↦ sw ∗
      "numSignatures" ∷ numSignatures_ptr ↦ nsw ∗
      "Hinfos" ∷ ownInfos ptrs infos ∗
      "%Hinv" ∷ ⌜sint.Z pw = (t : Int) - 1 ∧ sint.Z npw = k + 1 - t ∧ sint.Z sw = si ∧
        sint.Z nsw = ns ∧ t ≤ k.toNat ∧ si + ns = ms.toNat ∧ infos.length = ms.toNat ∧
        multiSigLoop ops (witnessV0Env m v) code ((tail.take k.toNat).drop t) infos si ns
          (k.toNat + 1 - t) = M0 ∧
        infos.map ParsedSigInfo.signature = tail2.take ms.toNat⌝)
    $$ [pubKeyIdx numPubKeys signatureIdx numSignatures Hinfos]
  · iexists 0, 0, ms.toNat, W64 (-1), W64 k + W64 1, W64 0, W64 ms,
      (tail2.take ms.toNat).map ParsedSigInfo.fresh
    iframe
    ipureintro
    refine ⟨rfl, by rw [hk1]; simp, rfl, by rw [hmZ]; omega, by omega, by omega,
      by simp; omega, ?_, ?_⟩
    · rw [hM0]; simp only [List.drop_zero, Nat.sub_zero]; rfl
    · simp [List.map_map, Function.comp_def, ParsedSigInfo.fresh]
  ihave ⟨%Hksl, Hks⟩ := ownSlice_len_keep ksl _ slots $$ Hks
  ihave %Hkl := ownKeys_length slots _ $$ Hkeys
  simp only [List.length_take, hkl, min_eq_left] at Hkl
  have hkslZ : sint.Z ksl.len = (k.toNat : Int) := by rw [sliceLen_Z Hksl, Hkl]
  have hnfE : SigEnv.hasFlag (witnessV0Env m v) flagNullFail = hasFlagBit m.flags (W32 512) :=
    rfl
  simp only [witnessV0Env] at hnfE
  simp only [hnfE] at hR
  wp_for IH
  obtain ⟨hpw, hnpw, hsw, hnsw, ht, hsins, hil, hM, hsigs⟩ := Hinv
  wp_if_destruct
  · -- Signatures remain.
    have hns : 0 < ns := by rw [l0, hnsw] at Hif; omega
    have hnpw1 : sint.Z (npw - W64 1) = k - t := by rw [sint_sub_one _ (by omega), hnpw]; ring
    have hpw1 : sint.Z (pw + W64 1) = t := by
      rw [sint_succ pw ⟨by omega, by omega⟩, hpw]; ring
    wp_if_destruct
    · -- More signatures than keys left: `false`.
      have hbig : ns > k.toNat + 1 - t - 1 := by rw [hnpw1, hnsw] at Hif; omega
      rw [multiSigLoop_false ops _ code _ infos si (by omega) (by omega)] at hM
      wp_for_post
      simp only [txscript.v2.ScriptVerifyNullFail]
      wp_apply wpHasFlag vm m.flags (W32 512) $$ [$Hf] as Hf
      rw [← hM] at hR
      cases hnfb : hasFlagBit m.flags (W32 512)
      · wp_auto
        wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        simp only [hnfb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hR
        subst hR
        unfold MultiSigPost
        isplitr
        · ipureintro; trivial
        isplitl [Hd]
        · iExactEq Hd; simp only [pushBool, pushByteArray, boolBytes_eq_ofU8]; rfl
        · unfold ownNumOps; iexists nops + W64 k; iframe; ipureintro; simp only [pushBool,
            pushByteArray]; rw [hops]; omega
      -- NULLFAIL set: the scan over the signatures for a non-empty one.
      simp only [hnfb, Bool.not_false, Bool.true_and] at hR
      wp_auto
      ihave IH2 : iprop(∃ (iw : w64) (j : Nat) (q : Loc),
          "i" ∷ i_ptr ↦ iw ∗ "sig" ∷ sig_ptr ↦ q ∗ "Hinfos" ∷ ownInfos ptrs infos ∗
          "%Hj" ∷ ⌜sint.Z iw = j ∧ j ≤ ms.toNat ∧
            ∀ x ∈ infos.take j, x.signature = []⌝) $$ [i sig Hinfos]
      · iexists W64 0, 0, _
        iframe
        ipureintro
        exact ⟨rfl, by omega, by simp⟩
      wp_for IH2
      wp_if_destruct
      · -- Signatures remain to scan.
        have hjm : j < ms.toNat := by rw [Hj.1, hsl] at Hif; omega
        obtain ⟨info, hinfo⟩ : ∃ info, infos[j]? = some info :=
          Option.isSome_iff_exists.mp (by simp; omega)
        ihave ⟨%p, %Hp, Hinfo, Hclose⟩ := ownInfos_acc ptrs infos j info hinfo $$ Hinfos
        obtain ⟨sg, ps, pd⟩ := info
        unfold ownInfo
        icases Hinfo with ⟨%isl, Hpt, #Hsig⟩
        have hb : 0 ≤ sint.Z iw ∧ sint.Z iw < sint.Z ssl.len := by omega
        simp only [hb, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index ssl (sint.Z iw) ptrs (DFrac.own 1) p (by omega) $$ [Hss]
        on_goal 1 => (isplitl [Hss]; iexact Hss; ipureintro; rw [Hj.1]; simpa using Hp)
        iintro Hss
        wp_auto
        ihave %Hisl := ownSlice_len $$ Hsig
        have hislZ := sliceLen_Z Hisl
        simp only [TxscriptCrypto.ofU8, List.length_map] at hislZ
        have hsgj : (tail2.take ms.toNat)[j]? = some sg := by
          rw [← hsigs, List.getElem?_map, hinfo]; rfl
        wp_if_destruct
        · -- A non-empty signature: `ErrNullFail`.
          have hne : sg ≠ [] := by
            intro h; subst h; simp at hislZ; rw [hislZ] at Hif; simp at Hif
          have hany : ((tail2.take ms.toNat).any fun sig => decide (sig.length > 0)) = true := by
            rw [List.any_eq_true]
            exact ⟨sg, List.mem_of_getElem? hsgj, by simpa [List.length_pos_iff] using hne⟩
          simp only [hany, ↓reduceIte] at hR
          try wp_auto
          simp only [txscript.v2.ErrNullFail]
          wp_apply wpScriptError
          wp_for_post
          iapply HΦ
          ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
          iframe
          ileft
          iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
            (by rw [hops]; omega))
          iframe
        · -- An empty signature: the next one.
          have he : sg = [] := by
            rcases sg with _ | ⟨b, t'⟩
            · rfl
            · simp at hislZ; exfalso; apply Hif; rw [hislZ]; simp
          wp_for_post
          iframe
          ispecialize Hclose $$ %(ParsedSigInfo.mk sg ps pd) [Hpt]
          · iexists isl; iframe; iexact Hsig
          rw [list_set_of_getElem? hinfo]
          iexists iw + W64 1, j + 1, p
          iframe
          ipureintro
          refine ⟨?_, by omega, ?_⟩
          · have : sint.Z (iw + W64 1) = sint.Z iw + 1 := sint_succ iw ⟨by omega, by omega⟩
            omega
          · intro x hx
            rw [List.take_add_one, hinfo] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact Hj.2.2 x hx
            · simp at hx; subst hx; exact he
      · -- Every signature is empty: push `false`.
        have hjm : j = ms.toNat := by rw [Hj.1, hsl] at Hif; omega
        have hany : ((tail2.take ms.toNat).any fun sig => decide (sig.length > 0)) = false := by
          rw [← hsigs, List.any_map, List.any_eq_false]
          intro x hx
          have := Hj.2.2 x (by rw [hjm, ← hil, List.take_length]; exact hx)
          simp [Function.comp_def, this]
        simp only [hany, Bool.false_eq_true, ↓reduceIte] at hR
        try wp_auto
        wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        subst hR
        unfold MultiSigPost
        isplitr
        · ipureintro; trivial
        isplitl [Hd]
        · iExactEq Hd; simp only [pushBool, pushByteArray, boolBytes_eq_ofU8]; rfl
        · unfold ownNumOps; iexists nops + W64 k; iframe; ipureintro; simp only [pushBool,
            pushByteArray]; rw [hops]; omega
    have hle : ¬ ns > k.toNat - t := by rw [hnpw1, hnsw] at Hif; omega
    have htk : t < k.toNat := by omega
    obtain ⟨info, hinfo⟩ : ∃ info, infos[si]? = some info :=
      Option.isSome_iff_exists.mp (by simp; omega)
    have hkeys := List.drop_eq_getElem_cons (l := tail.take k.toNat) (i := t) (by simp; omega)
    set pk := (tail.take k.toNat)[t]'(by simp; omega) with hpkdef
    have hpk : (tail.take k.toNat)[t]? = some pk := by rw [hpkdef]; exact List.getElem?_eq_getElem _
    have hnpk : k.toNat + 1 - t - 1 = k.toNat + 1 - (t + 1) := by omega
    rw [hkeys, multiSigLoop] at hM
    simp only [show ns ≠ 0 by omega, ↓reduceIte, hnpk,
      List.getD_eq_getElem?_getD, hinfo, Option.getD_some,
      show ¬ ns > k.toNat + 1 - (t + 1) by omega] at hM
    ihave ⟨%p, %Hp, Hinfo, Hclose⟩ := ownInfos_acc ptrs infos si info hinfo $$ Hinfos
    ihave ⟨%psl, %Hps, #Hpk⟩ := ownKeys_lookup slots _ t pk hpk $$ Hkeys
    obtain ⟨sg, ps, pd⟩ := info
    unfold ownInfo
    icases Hinfo with ⟨%isl, Hpt, #Hsig⟩
    have hb1 : 0 ≤ sint.Z sw ∧ sint.Z sw < sint.Z ssl.len := by omega
    simp only [hb1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ssl (sint.Z sw) ptrs (DFrac.own 1) p (by omega) $$ [Hss]
    on_goal 1 => (isplitl [Hss]; iexact Hss; ipureintro; rw [hsw]; simpa using Hp)
    iintro Hss
    wp_auto
    simp only at hM
    have hb2 : 0 ≤ sint.Z (pw + W64 1) ∧ sint.Z (pw + W64 1) < sint.Z ksl.len := by omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ksl (sint.Z (pw + W64 1)) slots (DFrac.own 1) psl (by omega)
      $$ [Hks]
    on_goal 1 => (isplitl [Hks]; iexact Hks; ipureintro; rw [hpw1]; simpa using Hps)
    iintro Hks
    wp_auto
    ihave %Hisl := ownSlice_len $$ Hsig
    have hislZ := sliceLen_Z Hisl
    simp only [TxscriptCrypto.ofU8, List.length_map] at hislZ
    by_cases hemp : sg = []
    · -- An empty signature: the key's encoding check (policy, clear), then
      -- the next key.
      subst hemp
      have hz : isl.len = W64 0 := by rw [w64_eq_iff_sint, hislZ]; rfl
      rw [decide_eq_true hz]
      wp_auto
      have hv0e : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = true := by
        simp [hprog, hwv]
      wp_apply wpCheckPubKeyEncoding vm m.flags m.witnessProgram m.witnessVersion psl (ofU8 pk)
        DFrac.discard $$ [$Hf $Hwp $Hwv] as %err0 ⟨Hf, Hwp, Hwv, -, %Herr0⟩
      on_goal 1 => iexact Hpk
      rw [hv0e, TxscriptCrypto.toU8_ofU8] at Herr0
      rcases h0 : checkPubKeyEncoding m.flags true pk with e0 | u0
      · -- A key encoding error (STRICTENC or WITNESS_PUBKEYTYPE).
        rw [h0] at Herr0
        obtain ⟨c, d, rfl⟩ := Herr0
        simp only [interface.mkOk]
        wp_auto
        wp_for_post
        simp only [List.length_nil, ↓reduceIte, witnessV0Env, h0] at hM
        rw [← hM] at hR
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
          (by rw [hops]; omega))
        iframe
      rw [h0] at Herr0
      change err0 = interface.nil at Herr0
      subst Herr0
      wp_auto
      wp_for_post
      simp only [List.length_nil, ↓reduceIte, witnessV0Env, h0] at hM
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk [] ps pd) [Hpt]
      · iexists isl; iframe; iexact Hsig
      rw [list_set_of_getElem? hinfo]
      iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, infos
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
        by omega, hsins, hil, hM, hsigs⟩
    -- A non-empty signature: split off the hash-type byte.
    obtain ⟨ginit, glast, hg⟩ :=
      (List.eq_nil_or_concat (ofU8 sg)).resolve_left (by simpa using hemp)
    rw [List.concat_eq_append] at hg
    have hsg : sg = toU8 ginit ++ [UInt8.ofBitVec glast] := by
      have h1 := congrArg toU8 hg
      rw [TxscriptCrypto.toU8_ofU8] at h1
      rw [h1, TxscriptCrypto.toU8_append]; rfl
    subst hsg
    rw [hg] at Hisl
    rw [hg]
    have hnz : isl.len ≠ W64 0 := by
      intro h; rw [h] at hislZ; simp at hislZ; omega
    rw [decide_eq_false hnz]
    wp_auto
    simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_one_ne_zero,
      ↓reduceIte, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.getD_some, List.dropLast_concat] at hM
    have hLi := sliceLen_Z Hisl
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hLi
    have hsub1 : sint.Z (isl.len - W64 1) = (ginit.length : Int) := by
      rw [sint_sub_one _ (by omega), hLi]; ring
    obtain ⟨Hb, Hget⟩ := sliceIdx Hisl (isl.len - W64 1) ginit.length hsub1 (by simp)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index isl _ (ginit ++ [glast]) DFrac.discard _ Hb.1
    on_goal 1 => (isplitr; iexact Hsig; ipureintro; exact Hget)
    iintro -
    have hgl : (ginit ++ [glast]).getD ginit.length 0 = glast := by simp
    rw [hgl]
    wp_auto
    ihave ⟨%Hsb, #Hinit⟩ := dropLast_slice isl ginit glast $$ Hsig
    simp only [Hsb.2, _root_.and_self, ↓reduceIte]
    wp_auto
    unfold ownSigGlobals ownParseGlobals
    icases Hg with ⟨⟨#Hecd, #Hho, #Hgo⟩, #Hsho, #Hle, #Hei⟩
    have hsigsX : ∀ x : ParsedSigInfo, x.signature = toU8 ginit ++ [UInt8.ofBitVec glast] →
        (infos.set si x).map ParsedSigInfo.signature = tail2.take ms.toNat :=
      fun x hx => by rw [map_signature_set hinfo hx]; exact hsigs
    clear hinfo
    revert hM
    cases pd
    on_goal 1 =>
      intro hM
      wp_auto
      wp_apply wpCheckHashTypeEncoding vm m.flags (W32 (uint.Z glast)) $$ [$Hf]
        as %err1 ⟨Hf, %Herr1⟩
      rw [ofBitVec_W32_uint] at Herr1
      rcases h1 : checkHashTypeEncoding m.flags (UInt8.ofBitVec glast).toUInt32 with e1 | u1
      · -- A hash-type encoding error (STRICTENC).
        rw [h1] at Herr1
        obtain ⟨c, d, rfl⟩ := Herr1
        simp only [interface.mkOk]
        wp_auto
        wp_for_post
        simp only [Bool.not_false, ↓reduceIte, witnessV0Env, h1, bind, Except.bind] at hM
        rw [← hM] at hR
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
          (by rw [hops]; omega))
        iframe
      rw [h1] at Herr1
      change err1 = interface.nil at Herr1
      subst Herr1
      wp_auto
      wp_apply wpCheckSignatureEncoding vm m.flags _ ginit $$ [$Hf] as %err2 ⟨Hf, %Herr2⟩
      on_goal 1 => (isplitr; iexact Hinit; iexact Hho)
      simp only [Bool.not_false, ↓reduceIte, witnessV0Env, h1, bind, Except.bind] at hM
      rcases h2 : checkSignatureEncoding m.flags (toU8 ginit) with e2 | u2
      · -- A DER error.
        rw [h2] at Herr2 hM
        obtain ⟨c, d, rfl⟩ := Herr2
        simp only [interface.mkOk]
        wp_auto
        wp_for_post
        rw [← hM] at hR
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
          (by rw [hops]; omega))
        iframe
      rw [h2] at Herr2 hM
      change err2 = interface.nil at Herr2
      subst Herr2
      wp_auto
      wp_apply wpECDSASignatureParses _ ginit DFrac.discard
      on_goal 1 => (isplitr; iexact Hinit; iexact Hgo)
      iintro -
      rw [ecdsaSignatureParses_eq_lax]
      simp only [hS] at hM
      cases hp : laxSignatureParses (toU8 ginit)
      · -- It does not parse: try the next key.
        rw [hp] at hM
        simp only [Bool.not_false, ↓reduceIte] at hM
        wp_auto
        wp_for_post
        iframe
        ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) false true)
          [Hpt]
        · iexists isl; iframe; rw [hg]; iexact Hsig
        iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
        iframe
        ipureintro
        exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
          by omega, hsins, by simp [hil], hM,
          hsigsX _ rfl⟩
      rw [hp] at hM
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
      wp_auto
      irevert Hf Hpt
      revert hM
      dsimp only
      clear hp h2 ps
    on_goal 2 =>
      intro hM
      cases ps
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hM
        wp_auto
        wp_for_post
        iframe
        ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) false true)
          [Hpt]
        · iexists isl; iframe; rw [hg]; iexact Hsig
        iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
        iframe
        ipureintro
        exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
          by omega, hsins, by simp [hil], hM,
          hsigsX _ rfl⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, witnessV0Env] at hM
      wp_auto
      irevert Hf Hpt
      revert hM
    merge_two_goals
    intro hM
    iintro Hf Hpt
    -- A parsed signature: the key's encoding, its parse, the sighash and ECDSA.
    simp only [hP] at hM
    have hv0 : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = true := by
      simp [hprog, hwv]
    wp_apply wpCheckPubKeyEncoding vm m.flags m.witnessProgram m.witnessVersion psl (ofU8 pk)
      DFrac.discard $$ [$Hf $Hwp $Hwv] as %err3 ⟨Hf, Hwp, Hwv, -, %Herr3⟩
    on_goal 1 => iexact Hpk
    rw [hv0, TxscriptCrypto.toU8_ofU8] at Herr3
    rcases h3 : checkPubKeyEncoding m.flags true pk with e3 | u3
    · -- A key encoding error (STRICTENC or WITNESS_PUBKEYTYPE).
      rw [h3] at Herr3
      obtain ⟨c, d, rfl⟩ := Herr3
      simp only [interface.mkOk]
      wp_auto
      wp_for_post
      simp only [h3] at hM
      rw [← hM] at hR
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      ileft
      iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe
    rw [h3] at Herr3
    change err3 = interface.nil at Herr3
    subst Herr3
    simp only [h3] at hM
    wp_auto
    wp_apply C.ecdsaPubKeyParses psl (ofU8 pk) DFrac.discard
    on_goal 1 => iexact Hpk
    iintro -
    rw [TxscriptCrypto.toU8_ofU8]
    cases hk : (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome
    · -- The key does not parse: try the next key.
      rw [hk] at hM
      simp only [Bool.not_false, ↓reduceIte] at hM
      wp_auto
      wp_for_post
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) true true)
        [Hpt]
      · iexists isl; iframe; rw [hg]; iexact Hsig
      iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
        by omega, hsins, by simp [hil], hM,
        hsigsX _ rfl⟩
    rw [hk] at hM
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
    wp_auto
    wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion (W64 0)
      $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
    rw [hv0]
    wp_auto
    -- The hash cache: `vm.hashCache`, or one built by `newTxSigHashes`.
    wp_join (Q := fun r => iprop(
        (⌜r = executeVal⌝ ∗ vm_ptr ↦ vm ∗ «$res0_ptr» ↦ (interface.nil : GoInterface) ∗
          ∃ sh : Loc, sigHashes_ptr ↦ sh ∗ ownTxSigHashes sh tx spent) ∨
        (⌜r = returnVal #()⌝ ∗ vm_ptr ↦ vm ∗
          (∃ d : GoString, «$res0_ptr» ↦
            (interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d))) ∗
          ⌜v.hashCache = null ∧ ¬ TxscriptSighash.SigHashesBuildable tx.body spent outs⌝)))
      at (if: _ then _ else _) with [sigHashes vm «$res0»]
    · by_cases hhcn : v.hashCache = null
      · obtain ⟨hl, hag⟩ := hent hhcn
        rw [decide_eq_true hhcn]
        wp_auto
        wp_apply (TxscriptSighash.wpNewTxSigHashes_entries C K _ tx D.le v.prevOuts spent outs
          hspent hl hag) $$ [] as %sh0 Hpost0
        · isplitr; iexact Htx; isplitr; iexact Hprev; iexact Hle
        icases Hpost0 with (%Hn | ⟨#Hsh0, %Hb⟩)
        · rw [decide_eq_true Hn.1]
          wp_auto
          simp only [txscript.v2.ErrMissingPrevOut]
          wp_apply wpScriptError
          iright
          isplitr
          · ipureintro; first | rfl | trivial
          iframe
          ipureintro
          exact ⟨hhcn, Hn.2⟩
        · ihave %Hsh0n : ⌜sh0 ≠ null⌝ $$ []
          · unfold TxscriptSighash.ownTxSigHashes; icases Hsh0 with ⟨%h, -⟩; ipureintro; exact h
          rw [decide_eq_false Hsh0n]
          wp_auto
          ileft
          isplitr
          · ipureintro; first | rfl | trivial
          iframe
          iexact Hsh0
      · rw [decide_eq_false hhcn]
        wp_auto
        ileft
        isplitr
        · ipureintro; first | rfl | trivial
        iframe
        unfold ownHashCache
        simp only [hhcn, ↓reduceIte]
        iexact Hcache
    iintro HQ
    icases HQ with (⟨%Hv, vm, «$res0», %sh, sigHashes, #Hsh⟩ |
      ⟨%Hv, vm, ⟨%d, «$res0»⟩, %Hmiss⟩)
    rotate_left
    · subst Hv
      wp_auto
      wp_for_post
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      iright
      isplitr
      · ipureintro; exact ⟨Hmiss.1, Hmiss.2, d, rfl⟩
      isplitl [Hd]
      · iexists _; iexact Hd
      · iexists (sint.Z (nops + W64 k)).toNat
        unfold ownNumOps
        iexists nops + W64 k
        iframe
        ipureintro; rw [hops]; omega
    subst Hv
    wp_auto
    ihave #HV0 := TxscriptSighash.ownTxSigHashes_sigHashesV0 sh tx spent hv0in $$ Hsh
    wp_apply (TxscriptSighash.wpCalcWitnessSignatureHashRaw K sub
      (v.scriptBytes.drop (sint.Z lcs).toNat) sh (W32 (uint.Z glast)) _ tx v.txIdx v.inputAmount
      D.le D.errIdx hidx) $$ [] as %h %herr Hh
    · isplitr; iexact Hsub; isplitr; iexact HV0; isplitr; iexact Htx; isplitr; iexact Hle
      iexact Hei
    simp only [hidx2, ↓reduceIte]
    icases Hh with ⟨%Herr0, Hh⟩
    subst Herr0
    imod ownSlice_persist $$ Hh with #Hh
    wp_auto
    rw [hwcode]
    have hlen : (ofU8 (_root_.BtcLean.Script.Sighash.witnessV0 code
        (UInt64.ofBitVec v.inputAmount) tx (sint.Z v.txIdx).toNat
        (UInt32.ofBitVec (W32 (uint.Z glast)))).bytes).length = 32 := by
      simp
    wp_apply wpCheckSignatureECDSA D C v.sigCache «$a1_ptr» _ (ofU8 pk) ginit _ rfl hlen
      $$ [$«$a1»]
    on_goal 1 => (
      isplitr; iexact Hpk; isplitr; iexact Hinit; isplitr; iexact Hh; isplitr; iexact Hgo
      iexact Hsho)
    iintro -
    rw [hW] at hM
    simp only at hM
    have hval : _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 (ofU8 pk))
        (toU8 ginit) (toU8 (ofU8 (_root_.BtcLean.Script.Sighash.witnessV0 code
          (UInt64.ofBitVec v.inputAmount) tx (sint.Z v.txIdx).toNat
          (UInt32.ofBitVec (W32 (uint.Z glast)))).bytes)) =
        ops.ecdsaVerify pk (toU8 ginit)
          (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
            (sint.Z v.txIdx).toNat (UInt8.ofBitVec glast).toUInt32).bytes := by
      rw [hV, ofBitVec_W32_uint]; simp only [TxscriptCrypto.toU8_ofU8]
    rw [hval]
    cases hvv : ops.ecdsaVerify pk (toU8 ginit)
        (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
          (sint.Z v.txIdx).toNat (UInt8.ofBitVec glast).toUInt32).bytes
    · -- No match: the next key, same signature.
      rw [hvv] at hM
      simp only [Bool.false_eq_true, ↓reduceIte] at hM
      wp_auto
      wp_for_post
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) true true)
        [Hpt]
      · iexists isl; iframe; rw [hg]; iexact Hsig
      iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
        by omega, hsins, by simp [hil], hM,
        hsigsX _ rfl⟩
    · -- A match: the next key and the next signature.
      rw [hvv] at hM
      simp only [↓reduceIte] at hM
      wp_auto
      wp_for_post
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) true true)
        [Hpt]
      · iexists isl; iframe; rw [hg]; iexact Hsig
      iexists t + 1, si + 1, ns - 1, pw + W64 1, npw - W64 1, sw + W64 1, nsw - W64 1, _
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring,
        by rw [sint_succ sw ⟨by omega, by omega⟩, hsw]; push_cast; ring,
        by rw [sint_sub_one _ (by omega), hnsw]; omega,
        by omega, by omega, by simp [hil], hM,
        hsigsX _ rfl⟩
  -- No signature left: `true`.
  have hns : ns = 0 := by rw [l0, hnsw] at Hif; omega
  subst hns
  rw [multiSigLoop] at hM
  simp only [↓reduceIte] at hM
  wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) true $$ [$Hd] as Hd
  iapply HΦ
  ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
  iframe
  ileft
  rw [← hM] at hR
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hR
  subst hR
  unfold MultiSigPost
  isplitr
  · ipureintro; trivial
  isplitl [Hd]
  · iExactEq Hd; simp only [pushBool, pushByteArray, boolBytes_eq_ofU8]; rfl
  · unfold ownNumOps; iexists nops + W64 k; iframe; ipureintro; simp only [pushBool,
      pushByteArray]; rw [hops]; omega


/-- **`opcodeCheckMultiSig` in a witness v0 script.** With no taproot context
and a version 0 witness program, under `PolicyOff`, with the last code
separator inside the running script and the script code from it on not a
P2WPKH program, an input index naming an input, a hash cache that is `nil` or
built for the represented transaction and spent outputs (one per input, some
counting as version 0), fully resolved previous outputs when the cache is
`nil`, an operation count below `2 ^ 62` and a small data stack,
`opcodeCheckMultiSig` returns the Go-order model's outcome
`checkMultiSig ops (witnessV0Env m v) s` on the data stack and `numOps`
(`MultiSigPost`), and leaves the mode and `lastCodeSep` unchanged (module
header). -/
theorem wpOpcodeCheckMultiSigWitnessV0
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (lcs nops : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram ≠ slice.nil)
    (hwv : m.witnessVersion = W64 0)
    (hpol : PolicyOff m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hp2wpkh : isP2WPKHProgram (v.scriptBytes.drop (SigEnv.lastCodeSep s)) = false)
    (hnops : sint.Z nops = (s.opCount : Int)) (hopc : s.opCount < 2 ^ 62)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (outs : List (Option _root_.BtcLean.TxOut))
    (houts : v.hashCache = null → outs = allPrevOuts spent)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0in : hasV0Inputs tx.body spent = true)
    (hsmall : s.stack.length < 2 ^ 30)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hW : ∀ code ht, ops.witnessV0Sighash code ht =
      some (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
        (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"numOps" vm ↦ nops ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        ownPrevOuts v.prevOuts outs ∗ ownHashCache v.hashCache tx spent ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckMultiSig [])) (Val #opp))
        (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        MultiSigPost vm m (checkMultiSig ops (witnessV0Env m v) s) err }} := by
  iintro %Φ Hpre HΦ
  have hb := buildsCache_of_allPrevOuts (body := tx.body) hspent houts
  iapply (wpOpcodeCheckMultiSigWitnessV0_any D C K ops vm opp dataSl m s v tx spent lcs nops
    htap hprog hwv hpol.toMinimal hsi hlcs hlcs2 hp2wpkh hnops hopc hidx hidx2 outs
    (fun h => ⟨(hb h).1, (hb h).2.1⟩) hspent hv0in hsmall hP hS hV hW) $$ [$Hpre]
  inext
  iintro %err ⟨H1, H2, H3, Hpost⟩
  icases Hpost with (Hpost | ⟨%Hmiss, -⟩)
  · iapply HΦ; iframe
  · exact absurd (hb Hmiss.1).2.2 Hmiss.2.1

end

end Sig
end TxscriptEngine
end Perennial
