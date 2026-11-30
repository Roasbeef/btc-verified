import Txscript.Engine.Loop.ExecWitnessCall

/-!
  # Joining the end-of-script branches of `Step` for a witness program spend

  At the end of its `switch`, `Step` is in one of three states: an error was
  returned; the engine is between two scripts (`ownBetweenW`, which is
  `ownBetween` of `ExecBetween.lean` with any value in `lastCodeSep`, which
  `Step` resets next); or, after an outcome of `verifyWitnessProgram` that
  runs no script, the index is past the last script (`ownDoneAt`: what
  `CheckErrorCondition(true)` reads, `lastCodeSep`, and the verdict being its
  decision). `witness_join` sends what `wpWitnessCall` leaves to one of them.

  Checked claims:
  * `ownCodeSep_W`: the code separator's ownership gives the relaxed one.
  * `extrasChecker_run`, `extrasChecker_tap`: the represented checker after a
    witness v0 run (unchanged) and after a tapscript run (the outcome's annex
    and tapleaf hash).
  * `witness_join`: by outcome, an error with a false verdict; a state
    between two scripts satisfying `Between`; or the index past the last
    script with the verdict being the final check's decision.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable)
open _root_.BtcLean.Script (Context ExecState SpendContext castToBool)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasChecker ownExtrasRest ownElements)

/-- After a witness v0 run, the represented checker is unchanged. -/
theorem extrasChecker_run [GooseExts] (sc : SpendContext) (ex : ExtrasState)
    (c : _root_.BtcLean.Script.SignatureChecker) (ss x : GoSlice)
    (h : extrasChecker sc ex c) : extrasChecker sc (runExtras ex ss x) c := h

/-- After a tapscript run, the represented checker is the spend's with the
outcome's annex and a tapleaf hash with the outcome's bytes. -/
theorem extrasChecker_tap [GooseExts] (sc : SpendContext) (ex : ExtrasState)
    (c : _root_.BtcLean.Script.SignatureChecker) (ss x a : GoSlice) (ab : List w8)
    (l : List UInt8) (annex : Option (List UInt8)) (h : _root_.BtcLean.Hash256)
    (hc : extrasChecker sc ex c) (ha : (if a = slice.nil then none else some (toU8 ab)) = annex)
    (hb : h.bytes = l) :
    extrasChecker sc (tapExtras ex ss x a ab l annex h) (sc.signatureChecker annex (some h)) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hc
  refine ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro leaf hl
  simp only [tapExtras, Option.some.injEq] at hl
  subst hl
  refine ⟨ha.symm, ?_⟩
  simp only [tapExtras]
  rw [hb]
  exact TxscriptCrypto.toU8_ofU8 l

noncomputable section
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

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- The code separator with any value in `lastCodeSep` (module header). -/
def ownCodeSepW (vm : Loc) (m : EngineMode) (cs : Option _root_.BtcLean.Script.CodeSeparator) :
    IProp GF :=
  iprop((∃ w : w64, engineField go!"lastCodeSep" vm ↦ w) ∗
    (if m.taprootCtx = null then True
     else tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos cs))

/-- The code separator's ownership gives the relaxed one. -/
theorem ownCodeSep_W (vm : Loc) (m : EngineMode)
    (cs : Option _root_.BtcLean.Script.CodeSeparator) :
    ownCodeSep (GF := GF) vm m cs ⊢ ownCodeSepW vm m cs := by
  unfold ownCodeSep ownCodeSepW
  iintro ⟨⟨%w, Hw, -⟩, Hp⟩
  iframe Hp
  iexists w
  iexact Hw

/-- The scripts' elements are as many as their byte strings. -/
theorem ownScripts_len (SL : List GoSlice) (BL : List (List UInt8)) :
    ownScripts (GF := GF) SL BL ⊢ ⌜SL.length = BL.length⌝ := by
  unfold ownScripts
  iintro ⟨%h, -⟩
  ipureintro
  exact h

/-- `ownEngineAt` with the relaxed code separator. -/
def ownEngineAtW (sc : SpendContext) (vm : Loc) (m : EngineMode) (j : w64) (ex : ExtrasState)
    (s : ExecState) : IProp GF :=
  iprop(ownMode vm m ∗ ownDStack vm m s.stack ∗ ownAStack vm m s.altStack ∗
    ownCondStack vm s.conditions ∗ ownNumOps vm s.opCount ∗
    ownCodeSepW vm m s.codeSeparator ∗ ownTapBudget m s.validationWeight ∗
    (∃ tst, ownTokenizer (tokenizerRef vm) tst) ∗
    ownExtras GF sc vm { m with scriptIdx := j } ex)

/-- **The engine between two scripts** (module header): `ownBetween` with the
relaxed code separator. -/
def ownBetweenW (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) (m : EngineMode) (j : w64)
    (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8)) (items : List (List w8)) :
    IProp GF :=
  iprop(ownEngineAtW sc vm m j ex s ∗ ownSliceCap GoSlice ex.sig.scripts (DFrac.own 1) ∗
    ownScripts ex.sig.scriptList BL ∗ ownElements ex.saved items ∗ isOpcodeTable tbl ∗
    ⌜tokenizerRef vm ≠ null ∧ Between P sc m ex s BL items⌝)

/-- **The index past the last script** (module header): what
`CheckErrorCondition(true)` reads, `lastCodeSep`, and the verdict being its
decision. -/
def ownDoneAt (P : SpendParams) (vm : Loc) : IProp GF :=
  iprop(∃ (m : EngineMode) (scr : GoSlice) (must : Bool) (st : List (List UInt8)) (lw : w64),
    ownMode vm m ∗ engineField go!"scripts" vm ↦ scr ∗ ownMust m must ∗ ownDStack vm m st ∗
    engineField go!"lastCodeSep" vm ↦ lw ∗
    ⌜m.scriptIdx = scr.len ∧ 0 ≤ sint.Z scr.len ∧ sint.Z scr.len < 8 ∧
      P.verdict = checkErrorB m scr.len must true st ∧ st.length < 2 ^ 31⌝)

/-- **What the call leads to** (module header). At the end of the
scriptPubKey (native, `k = 2`) or redeem script (nested, `k = 3`) stage of a
spend recording `(pv, pp)`, with the finished script's state `s1` holding the
program on its version push, the scripts `BL` (`k` of them, held by the
`scripts` slice of length `k`), the verdict being the rule's
a true top and `verifyWitnessProgram` succeeding, a version 0 program's
witness of at most 1,000 items, the witness's Go size below `2 ^ 31 - 50`,
and `StageRel.falseProg` for a program reading as false:
what `wpWitnessCall` leaves, with the alt stack,
condition stack and counter reset and the rest of the engine, is a non-`nil`
error with a false verdict, or `nil` with the engine between two scripts
(`Between`) or past the last script (`ownDoneAt`). -/
theorem witness_join (ops : Sig.SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (P : SpendParams) (sc : SpendContext) (hsc : P.sc = sc)
    (F : EngineFrame TokenizerState ExtrasState) (stage0 : Stage) (ctx0 : Context)
    (BL0 stI0 : List (List UInt8)) (wI0 : Int) (hrel : StageRel P stage0 F ctx0 BL0 stI0 wI0)
    (hdmin : F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData)
    {pv : Nat} {pp : List UInt8} (hw : P.wp = some (pv, pp))
    (vm tbl : Loc) (s1 : ExecState) (BL : List (List UInt8)) (items : List (List w8)) (k : Nat)
    (hBL : BL.length = k) (hk : k = if P.bip16 then 3 else 2) (htap : F.mode.taprootCtx = null)
    (hlen : F.extra.sig.scripts.len = W64 (k : Int)) (hcond : s1.conditions = [])
    (x : List UInt8) (hst : s1.stack = [pp, x]) (hxl : x.length ≤ 1)
    (hxb : castToBool x = decide (pv ≠ 0)) (hv16 : pv ≤ 16)
    (hwl : pv = 0 → P.witness.length ≤ 1000) (hsize : Setup.goWitnessSize P.witness + 50 < 2 ^ 31)
    (hverW : P.verdict = (topTrue s1.stack &&
      okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags P.sc P.witness pv pp P.bip16)))
    (hchk : extrasChecker sc F.extra (P.sc.signatureChecker none none)) (err : GoInterface) :
    (callPost sc vm { F.mode with scriptIdx := W64 (k : Int) } F.mode.scriptIdx F.extra s1.stack
        (callOutcome sc ops { F.mode with scriptIdx := W64 (k : Int) } P.witness s1.stack) err ∗
      ownAStack vm F.mode [] ∗ ownCondStack vm [] ∗ ownNumOps vm 0 ∗
      ownCodeSep vm F.mode s1.codeSeparator ∗ (∃ tst, ownTokenizer (tokenizerRef vm) tst) ∗
      ownScripts F.extra.sig.scriptList BL ∗ ownElements F.extra.saved items ∗ isOpcodeTable tbl ∗
      ⌜tokenizerRef vm ≠ null⌝ : IProp GF) ⊢
    ⌜err ≠ interface.nil ∧ P.verdict = false⌝ ∨
      (⌜err = interface.nil⌝ ∗
        ((∃ (m : EngineMode) (j : w64) (ex : ExtrasState) (st : ExecState)
            (BL' : List (List UInt8)) (its : List (List w8)),
            ownBetweenW P sc vm tbl m j ex st BL' its) ∨
          ownDoneAt P vm)) := by
  subst hsc
  have hk4 : k < 4 := by rw [hk]; split <;> omega
  have hk2 : 2 ≤ k := by rw [hk]; split <;> omega
  have hkZ : sint.Z (W64 (k : Int)) = k := sint_W64_small k (by omega)
  have hwm := hrel.witness
  rw [hw] at hwm
  obtain ⟨hwv, hbytes, hwpne⟩ := hwm
  have hvn : (W64 (pv : Int)).toNat = pv := toNat_W64_small pv hv16
  have hb16 : F.mode.bip16 = P.bip16 := hrel.bip16
  have hcl : hasFlagBit F.mode.flags flagCleanStack = false := by
    rw [hrel.word]; exact hrel.cleanOff
  by_cases hp : castToBool pp = true ∨ pv = 0
  swap
  · have hpf : castToBool pp = false := by simpa using (not_or.mp hp).1
    have hpv : pv ≠ 0 := (not_or.mp hp).2
    by_cases hoff : pv = 1 ∧ pp.length = 32 ∧ P.bip16 = false ∧
        hasFlagBit F.mode.flags flagTaproot = false
    · -- the TAPROOT flag off: `verifyWitnessProgram` returns, and the final
      -- check reads the program
      obtain ⟨hv1, hl32, hbf, htf⟩ := hoff
      have hacc : callOutcome P.sc ops { F.mode with scriptIdx := W64 (k : Int) } P.witness
          s1.stack = .accept := by
        unfold callOutcome
        simp only
        rw [hwv, hvn, hbytes, TxscriptCrypto.toU8_ofU8, hst, hb16, htf]
        unfold Setup.goWitnessOutcome
        simp [hv1, hl32, hbf]
      rw [hacc]
      iintro ⟨Hcp, Has, Hc, Hn, Hcs, Ht, #Hscr, #Hsaved, #Htbl, %Htnn⟩
      unfold ownCodeSep
      icases Hcs with ⟨⟨%lw, Hlcs, -⟩, -⟩
      unfold callPost
      icases Hcp with ⟨%Herr, Hm, Hds, Hs⟩
      iright
      isplitr
      · ipureintro; exact Herr
      iright
      unfold ownDoneAt
      iexists { F.mode with scriptIdx := W64 (k : Int) }, F.extra.sig.scripts, false, s1.stack,
        lw
      iframe Hm Hs Hds Hlcs
      isplitl []
      · unfold ownMust
        simp only [htap, ↓reduceIte]
        itrivial
      ipureintro
      refine ⟨hlen.symm, by rw [hlen, hkZ]; omega, by rw [hlen, hkZ]; omega, ?_,
        by rw [hst]; simp⟩
      rw [hverW, hst, done_accept_top { F.mode with scriptIdx := W64 (k : Int) } _ false pp x
        htap (hwv.trans (by rw [hv1]; rfl)) hcl (by simp [hlen])]
      simp [topTrue, hpf]
    -- a program reading as false otherwise: `verifyWitnessProgram` rejects the stack
    have hnot : ¬ (pv = 1 ∧ pp.length = 32 ∧ P.bip16 = false) := by
      rintro ⟨h1, h2, h3⟩
      cases htf : hasFlagBit F.mode.flags flagTaproot
      · exact hoff ⟨h1, h2, h3, htf⟩
      · exact (hrel.falseProg pv pp hw hpf).2 ⟨h1, h2, h3, by rw [← hrel.word]; exact htf⟩
    have hrs : callOutcome P.sc ops { F.mode with scriptIdx := W64 (k : Int) } P.witness
        s1.stack = .rejectStack := by
      unfold callOutcome
      simp only
      rw [hwv, hvn, hbytes, TxscriptCrypto.toU8_ofU8, hst, hb16]
      exact outcome_rejectStack_of_false hpf hpv hnot
    rw [hrs]
    iintro ⟨Hcp, -⟩
    unfold callPost
    icases Hcp with %Herr
    ileft
    ipureintro
    refine ⟨Herr, ?_⟩
    rw [hverW, hst]
    simp [topTrue, hpf]
  have hverW' : P.verdict =
      okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags P.sc P.witness pv pp
        P.bip16) := by
    by_cases hpt : castToBool pp = true
    · rw [hverW, hst]; simp [topTrue, hpt]
    · have hpf : castToBool pp = false := by simpa using hpt
      have hpv : pv = 0 := hp.resolve_left hpt
      have hrej := (hrel.falseProg pv pp hw hpf).1 hpv
      subst hpv
      rw [hverW, hst, hrej]; simp [topTrue, hpf]
  have hvc := verdict_call P P.sc rfl ops hP hS { F.mode with scriptIdx := W64 (k : Int) }
    hrel.word hwv hv16 hbytes s1.stack (by simpa [hb16] using hverW')
  have hO0 : callOutcome P.sc ops { F.mode with scriptIdx := W64 (k : Int) } P.witness s1.stack =
      Setup.goWitnessOutcome (hasFlagBit F.mode.flags flagTaproot) pv pp F.mode.bip16 P.witness
        [pp, x] (fun sig => Setup.keySpendVerdict ops P.sc.spentOutputs P.sc.tx
          P.sc.index (_root_.BtcLean.Script.Taproot.annex? P.witness) pp sig) := by
    unfold callOutcome
    simp only
    rw [hwv, hvn, hbytes, TxscriptCrypto.toU8_ofU8, hst]
  generalize hO : callOutcome P.sc ops { F.mode with scriptIdx := W64 (k : Int) } P.witness
    s1.stack = O at hvc hO0 ⊢
  iintro ⟨Hcp, Has, Hc, Hn, Hcs, Ht, #Hscr, #Hsaved, #Htbl, %Htnn⟩
  unfold ownCodeSep
  icases Hcs with ⟨⟨%lw, Hlcs, -⟩, -⟩
  rcases O with _ | _ | _ | a | b | ⟨script, st', _ | ⟨annex, l, w'⟩⟩
  · -- reject
    unfold callPost
    icases Hcp with %Herr
    ileft
    ipureintro
    exact ⟨Herr, hvc⟩
  · -- rejectStack: not for a program on a version push
    rcases hp with hp | hp
    · exact absurd hO0.symm (outcome_ne_rejectStack hp hxl)
    · exact absurd hp (Setup.rejectStack_cases hO0.symm).1
  · -- accept
    unfold callPost
    icases Hcp with ⟨%Herr, Hm, Hds, Hs⟩
    iright
    isplitr
    · ipureintro; exact Herr
    iright
    unfold ownDoneAt
    iexists { F.mode with scriptIdx := W64 (k : Int) }, F.extra.sig.scripts, false, s1.stack, lw
    iframe Hm Hs Hds Hlcs
    isplitl []
    · unfold ownMust
      simp only [htap, ↓reduceIte]
      itrivial
    ipureintro
    have hv1 : pv = 1 := outcome_accept hO0.symm
    refine ⟨hlen.symm, by rw [hlen, hkZ]; omega, by rw [hlen, hkZ]; omega, ?_,
      by rw [hst]; simp⟩
    rw [hvc, hst]
    exact (done_accept { F.mode with scriptIdx := W64 (k : Int) } _ false pp x htap
      (hwv.trans (by rw [hv1]; rfl)) hcl (by simp [hlen]) (hp.resolve_right (by omega))).symm
  · -- succeed
    unfold callPost
    icases Hcp with ⟨%Herr, %t, %Ht, Hm, Hds, Hs, Hmust⟩
    iright
    isplitr
    · ipureintro; exact Herr
    iright
    unfold ownDoneAt
    iexists { F.mode with scriptIdx := W64 (k : Int), taprootCtx := t }, F.extra.sig.scripts,
      true, s1.stack, lw
    iframe Hm Hs Hds Hlcs Hmust
    ipureintro
    refine ⟨hlen.symm, by rw [hlen, hkZ]; omega, by rw [hlen, hkZ]; omega, ?_,
      by rw [hst]; simp⟩
    rw [hvc, done_succeed _ _ _ Ht]
  · -- keepBottom
    unfold callPost
    icases Hcp with ⟨%Herr, Hm, Hds, Hs⟩
    iright
    isplitr
    · ipureintro; exact Herr
    iright
    unfold ownDoneAt
    iexists { F.mode with scriptIdx := W64 (k : Int) }, F.extra.sig.scripts, false, [b], lw
    iframe Hm Hs Hds Hlcs
    isplitl []
    · unfold ownMust
      simp only [htap, ↓reduceIte]
      itrivial
    ipureintro
    obtain ⟨hv0, hbx⟩ := outcome_keepBottom hO0.symm
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some] at hbx
    subst hbx
    refine ⟨hlen.symm, by rw [hlen, hkZ]; omega, by rw [hlen, hkZ]; omega, ?_, by simp⟩
    have hwv0 : F.mode.witnessVersion ≠ W64 0 := by
      intro h
      rw [hwv] at h
      have := congrArg BitVec.toNat h
      rw [hvn] at this
      exact hv0 this
    rw [hvc]
    exact (done_keepBottom { F.mode with scriptIdx := W64 (k : Int) } _ false b htap hwv0 hcl
      (by simp [hlen]) (by rw [hxb]; simpa using hv0)).symm
  · -- a witness v0 run
    obtain ⟨hpv0, htok, hslen, hstl⟩ := outcome_run_v0 hO0.symm
    have hwl0 := hwl hpv0
    unfold callPost
    icases Hcp with ⟨%Herr, %ss, %xs, Hm, Hds, Hx, Hcap, #Hxs⟩
    iright
    isplitr
    · ipureintro; exact Herr
    ileft
    iexists { F.mode with scriptIdx := W64 (k : Int) }, F.mode.scriptIdx, runExtras F.extra ss xs,
      { s1 with stack := st', altStack := [], opCount := 0 }, BL ++ [script], items
    unfold ownBetweenW ownEngineAtW
    isplitl [Hm Hds Has Hc Hn Hlcs Ht Hx]
    · iframe Hm Hds
      isplitl [Has]
      · iExactEq Has; rfl
      isplitl [Hc]
      · iExactEq Hc; rw [hcond]
      isplitl [Hn]
      · iExactEq Hn; rfl
      isplitl [Hlcs]
      · unfold ownCodeSepW
        simp only [htap, ↓reduceIte]
        isplitl [Hlcs]
        · iexists lw; iexact Hlcs
        itrivial
      isplitl []
      · unfold ownTapBudget; simp only [htap, ↓reduceIte]; itrivial
      iframe Ht
      iExactEq Hx; rfl
    isplitl [Hcap]
    · iExactEq Hcap; rfl
    isplitl []
    · unfold ownScripts
      icases Hscr with ⟨%HSL, #Hall⟩
      simp only [runExtras]
      isplitl []
      · ipureintro; simp [HSL]
      rw [List.zip_append (by exact HSL)]
      iapply BigSepL.bigSepL_append.2
      isplitl []
      · iexact Hall
      simp only [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hxs
    isplitl []
    · iExactEq Hsaved; rfl
    isplitl []
    · iexact Htbl
    ipureintro
    refine ⟨Htnn, ?_⟩
    have hmn : ({ F.mode with scriptIdx := W64 (k : Int), taprootCtx := null } : EngineMode) =
        { F.mode with scriptIdx := W64 (k : Int) } := by rw [← htap]
    have hb := between_witness_run P P.sc F stage0 ctx0 BL0 stI0 wI0 hrel hdmin hw null
      (runExtras F.extra ss xs) { s1 with stack := st', altStack := [], opCount := 0 }
      (BL ++ [script]) items k script st' .witnessV0 (P.sc.signatureChecker none none) 0
      (by simp [hBL]) (by rw [← hBL]; simp) hk4 ⟨rfl, rfl, hcond, rfl⟩
      (fun h => absurd rfl h) (Or.inl ⟨rfl, rfl, hpv0, hk⟩) hvc (by omega) (by norm_num)
      (by omega) htok (extrasChecker_run P.sc F.extra _ ss xs hchk) hk (fun h => absurd rfl h)
      hrel.ready
    rw [hmn] at hb
    exact hb
  · -- a tapscript run
    obtain ⟨hpv1, -, -, -, htok, hstl, hmem, hw'⟩ := outcome_run_tap hO0.symm
    obtain ⟨h, hhb, hver'⟩ := hvc
    unfold callPost
    icases Hcp with ⟨%Herr, %ss, %xs, %a, %ab, %t, %Ht, Hm, Hds, Hcap, #Hxs, Hbud, Hcsp, %Hann,
      Hx⟩
    ispecialize Hx $$ %h %hhb
    iright
    isplitr
    · ipureintro; exact Herr
    ileft
    iexists { F.mode with scriptIdx := W64 (k : Int), taprootCtx := t }, F.mode.scriptIdx,
      tapExtras F.extra ss xs a ab l annex h,
      { s1 with
        stack := st', altStack := [], opCount := 0, codeSeparator := none
        validationWeight := w' }, BL ++ [script], items
    unfold ownBetweenW ownEngineAtW
    isplitl [Hm Hds Has Hc Hn Hlcs Hcsp Hbud Ht Hx]
    · iframe Hm Hds
      isplitl [Has]
      · iExactEq Has; rfl
      isplitl [Hc]
      · iExactEq Hc; rw [hcond]
      isplitl [Hn]
      · iExactEq Hn; rfl
      isplitl [Hlcs Hcsp]
      · unfold ownCodeSepW
        simp only [Ht, ↓reduceIte]
        isplitl [Hlcs]
        · iexists lw; iexact Hlcs
        iExactEq Hcsp; rfl
      isplitl [Hbud]
      · iExactEq Hbud; rfl
      iframe Ht
      iExactEq Hx; rfl
    isplitl [Hcap]
    · iExactEq Hcap; rfl
    isplitl []
    · unfold ownScripts
      icases Hscr with ⟨%HSL, #Hall⟩
      simp only [tapExtras]
      isplitl []
      · ipureintro; simp [HSL]
      rw [List.zip_append (by exact HSL)]
      iapply BigSepL.bigSepL_append.2
      isplitl []
      · iexact Hall
      simp only [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hxs
    isplitl []
    · iExactEq Hsaved; rfl
    isplitl []
    · iexact Htbl
    ipureintro
    refine ⟨Htnn, ?_⟩
    have hsl := Setup.length_le_goWitnessSize hmem
    exact between_witness_run P P.sc F stage0 ctx0 BL0 stI0 wI0 hrel hdmin hw t
      (tapExtras F.extra ss xs a ab l annex h)
      { s1 with
        stack := st', altStack := [], opCount := 0, codeSeparator := none
        validationWeight := w' }
      (BL ++ [script]) items k script st' .tapscript (P.sc.signatureChecker annex (some h)) w'
      (by simp [hBL]) (by rw [← hBL]; simp) hk4 ⟨rfl, rfl, hcond, rfl⟩
      (fun _ => ⟨rfl, rfl⟩) (Or.inr ⟨rfl, Ht, rfl⟩) hver' hstl (by rw [hw']; omega)
      (by omega) htok (extrasChecker_tap P.sc F.extra _ ss xs a ab l annex h hchk Hann hhb)
      hk (fun _ => by rw [hwv, hpv1]; rfl) hrel.ready

end
end

end Exec
end TxscriptEngine
end Perennial
