import Txscript.Engine.Setup.WitnessRule
import Txscript.Engine.FlagsMinimal
import Txscript.Engine.Setup.WitnessFetch
import Txscript.Engine.Setup.NewEngineFlags
import Txscript.Engine.Setup.Views
import Txscript.Engine.Setup.Tokenizer
import Txscript.Engine.Setup.PrevOuts
import Txscript.Sighash.NewTxSigHashes
import Txscript.Tokenizer.Parses
import Txscript.Engine.Setup.NewEngineFullFrame

/-!
  # `NewEngine`: the whole triple

  `wpNewEngine_policy` is the triple of the translated `NewEngine(scriptPubKey, tx,
  txIdx, flags, sigCache, hashCache, inputAmount, prevOutFetcher)` (snapshot
  of fork commit `47c2e87`) against the Lean rule, for an index naming input
  `inp` of a represented transaction. It walks the whole body in order: the
  empty-scripts check, the engine struct and the flag checks, the P2SH
  push-only check (setting `vm.bip16`), the script list and its size and
  parse loop, the script index (skipping an empty scriptSig), the stacks,
  `buildWitnessProgram` under the witness flag, the tokenizer over the first
  script, the copy of the transaction and the index, and the previous outputs
  and hash cache of a witness program spend. Each conditional statement both
  of whose branches continue is joined once (`wp_join`).

  The result is one of two outcomes:

  * a non-`nil` error, and then the Lean rule `verifyScript` fails the spend
    (for the flag word's consensus flags, the spend context with the given
    spent outputs, and the input's witness), or a policy rejection the rule
    does not model (`NewEnginePolicyRejects`): CLEANSTACK without P2SH and
    WITNESS (`CleanStackRejects`), or SIGPUSHONLY on a scriptSig that is not
    push-only (`SigPushOnlyRejects`); `scriptCheck_eq_false_of_error` turns the
    first into a `scriptCheck` failure;
  * a `nil` error and an engine `vm` with `ownStarted`: the `version` and
    `stepCallback` (`nil`) fields `Execute` reads, and, once they are given
    back, `ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx
    (ExecState.initial [] 0)`: the representation the loop layer's
    `refines_step` consumes, in the rule's initial state for the first script
    (`newEngineContext`: the scriptSig, or the scriptPubKey for an empty
    scriptSig, under the base signature version and the base checker); also
    the capacity and elements of the `scripts` slice, a non-`nil` tokenizer
    field and no saved stack; with the frame facts `NewEngineFrame`: mode
    fields, a fresh tokenizer, the witness fields of `recordedProgram`, the
    previous-output entries and hash cache by case, and the checks made.

  The program recorded is the one the rule verifies: `recordedProgram_rule`
  (`NewEngineFullRule.lean`).

  Assumptions (hypotheses of `wpNewEngine`):

  * the contracts the callees' triples assume: the tokenizer's
    `LittleEndianUint16Spec`/`LittleEndianUint32Spec`, the `standard.go`
    contracts (`IsScriptHashScriptContract`,
    `IsWitnessProgramScriptContract`, `ExtractWitnessProgramInfoContract`),
    `BytesEqualContract`,
    `ScriptCryptoContracts`, `SighashContracts`;
  * the opcode table (`isOpcodeTable`), the `binary.LittleEndian` variable,
    and a fetcher meeting `FetcherSpec` (a non-`nil` interface);
  * caller-side facts: a non-negative index naming input `inp`; one spent
    output per input; the fetcher agrees with the spent outputs
    (`FetcherAgrees`); a passed hash cache satisfies `ownHashCache` for this
    transaction and spent outputs; `inputAmount` is the signed input's spent
    amount; a scriptSig shorter than `2 ^ 31` bytes;
  * flag words: the policy bits of `PolicyOffMinimal` clear, and the witness
    bit only with the P2SH bit. With CLEANSTACK set, `NewEngine` rejects the
    word without P2SH and WITNESS and otherwise continues as with the bit
    clear (the values of the three bits are joined after the test). With
    MINIMALDATA set, `NewEngine` sets the minimal-data flag of both stacks;
    the frame records it (`NewEngineFrame.dstackMinimal`,
    `NewEngineFrame.astackMinimal`). With SIGPUSHONLY set, `NewEngine`
    rejects a scriptSig that is not push-only and otherwise continues as with
    the bit clear (the P2SH push-only test is then skipped as already made);
    the two values of the bit are joined after the test (`join_same_goals`).

  Snapshot bodies unfolded: `NewEngine`, `Engine.hasFlag`, `scriptError`,
  `IsPushOnlyScript`, `checkScriptParses`, `MakeScriptTokenizer`, and those
  of the callee triples (`Engine.buildWitnessProgram`, `fetchPrevOuts`,
  `prevOutsResolved`, `fetchInputPrevOut`, `newTxSigHashes`).

  Checked claims:
  * `ownWitnessFields_open`: the witness fields `buildWitnessProgram` leaves
    open into the two field points-tos, read-only program bytes, and their
    relation to the recorded program.
  * `wpNewEngine_policy`: the whole `NewEngine` triple described above.
  * `wpNewEngine`: its corollary with SIGPUSHONLY and CLEANSTACK clear: an
    error means the rule fails the spend.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.NewEngine [] txscript.v2.NewEngine.impl]
variable [FuncUnfold txscript.v2.IsPushOnlyScript [] txscript.v2.IsPushOnlyScript.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [txscript.v2.ScriptBuilder.TypeAssumptions]
variable [txscript.v2.ScriptBuilderOpt.TypeAssumptions]
variable [FuncUnfold txscript.v2.canonicalDataPushScript []
  txscript.v2.canonicalDataPushScript.impl]
variable [FuncUnfold txscript.v2.finalOpcodeData [] txscript.v2.finalOpcodeData.impl]
variable [FuncUnfold txscript.v2.IsWitnessProgram [] txscript.v2.IsWitnessProgram.impl]
variable [FuncUnfold txscript.v2.ExtractWitnessProgramInfo []
  txscript.v2.ExtractWitnessProgramInfo.impl]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.fetchInputPrevOut [] txscript.v2.fetchInputPrevOut.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- The witness fields `buildWitnessProgram` leaves for a recorded program:
version 0 and the `nil` slice for none; the version and a read-only slice of
the program for one. -/
noncomputable def ownWitnessFields (vm : Loc) : Option (Nat × List UInt8) → IProp GF
  | none => iprop(engineField go!"witnessVersion" vm ↦ W64 0 ∗
      engineField go!"witnessProgram" vm ↦ slice.nil)
  | some (v, p) => iprop(engineField go!"witnessVersion" vm ↦ W64 v ∗
      ∃ r : GoSlice, engineField go!"witnessProgram" vm ↦ r ∗ r ↦*□ ofU8 p)

/-- The witness fields of a recorded program are a witness version and a
program slice whose bytes are held read-only: version 0, the `nil` slice and
no bytes for no program; the program's version and bytes for a recorded one;
and a `nil` slice holds no bytes. -/
theorem ownWitnessFields_open (vm : Loc) (o : Option (Nat × List UInt8)) :
    (ownWitnessFields vm o : IProp GF) ⊢ ∃ (wv : w64) (wsl : GoSlice) (wb : List w8),
      engineField go!"witnessVersion" vm ↦ wv ∗ engineField go!"witnessProgram" vm ↦ wsl ∗
      wsl ↦*□ wb ∗ ⌜(match o with
        | none => wv = W64 0 ∧ wsl = slice.nil ∧ wb = []
        | some (v, p) => wv = W64 v ∧ wb = ofU8 p) ∧ (wsl = slice.nil → wb = [])⌝ := by
  rcases o with _ | ⟨v, p⟩
  · unfold ownWitnessFields
    iintro ⟨Hv, Hp⟩
    iexists W64 0, slice.nil, []
    iframe
    ihave Hn := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
    iframe Hn
    ipureintro
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
  · unfold ownWitnessFields
    iintro ⟨Hv, %r, Hp, #Hr⟩
    ihave %Hl := ownSlice_len $$ Hr
    iexists W64 v, r, ofU8 p
    iframe
    iframe Hr
    ipureintro
    refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
    rw [h] at Hl
    have : sint.nat slice.nil.len = 0 := rfl
    exact List.eq_nil_of_length_eq_zero (by omega)

/-- What `NewEngine` returns with an engine (module header): the `version`
and `stepCallback` fields (the latter `nil`), the engine representation for
the rule's initial state once both fields are given back, the capacity of the
`scripts` slice, its two elements holding the scriptSig and scriptPubKey
bytes, a non-`nil` tokenizer field and no saved stack. -/
noncomputable def ownStarted (vm : Loc) (sc : _root_.BtcLean.Script.SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : _root_.BtcLean.Script.Context)
    (sig : List UInt8) (pkBytes : List w8) : IProp GF :=
  iprop(engineField go!"version" vm ↦ F.mode.version ∗
    engineField go!"stepCallback" vm ↦ func.nil ∗
    (engineField go!"version" vm ↦ F.mode.version -∗
      engineField go!"stepCallback" vm ↦ func.nil -∗
      ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx
        (_root_.BtcLean.Script.ExecState.initial [] 0)) ∗
    ownSliceCap GoSlice F.extra.sig.scripts (DFrac.own 1) ∗
    (∃ s1 s2 : GoSlice, ⌜F.extra.sig.scriptList = [s1, s2]⌝ ∗ s1 ↦*□ ofU8 sig ∗
      s2 ↦*□ pkBytes) ∗
    ⌜tokenizerRef vm ≠ null ∧ F.extra.saved = slice.nil⌝)

/-- The SIGPUSHONLY policy rejection `NewEngine` makes: the bit is set and the
scriptSig is not push-only. The Lean rule has no such check. -/
def SigPushOnlyRejects (flags : BitVec 32) (sig : List UInt8) : Prop :=
  hasFlagBit flags flagSigPushOnly = true ∧ _root_.BtcLean.Script.isPushOnly sig = false

/-- The CLEANSTACK policy rejection `NewEngine` makes: the bit is set without
the P2SH and WITNESS bits (`ErrInvalidFlags`). -/
def CleanStackRejects (flags : BitVec 32) : Prop :=
  hasFlagBit flags flagCleanStack = true ∧ hasFlagBit flags flagBip16 = false ∧
    hasFlagBit flags flagWitness = false

/-- The policy rejections `NewEngine` makes that the Lean rule does not:
CLEANSTACK without P2SH and WITNESS, and SIGPUSHONLY on a scriptSig that is not
push-only. -/
def NewEnginePolicyRejects (flags : BitVec 32) (sig : List UInt8) : Prop :=
  CleanStackRejects flags ∨ SigPushOnlyRejects flags sig

open Lean Elab Tactic Meta in
/-- `join_same_goals`: close the second goal with the first when their types
agree, so that two branches reaching the same program point share one proof
(as `merge_two_goals` of `Sig/Go/MultiSigLegacy.lean`). -/
elab "join_same_goals" : tactic => do
  match ← getGoals with
  | g1 :: g2 :: rest =>
    let t1 ← g1.getType
    g2.withContext do
      let t2 ← g2.getType
      unless ← isDefEq t1 t2 do
        throwError m!"join_same_goals: the goals differ:{indentExpr t1}\n----{indentExpr t2}"
    g2.assign (mkMVar g1)
    setGoals (g1 :: rest)
  | _ => throwError "join_same_goals: two goals expected"

-- The two SIGPUSHONLY branches are joined by comparing two large goals.
set_option maxRecDepth 16384 in
/-- For an index naming input `inp` of a represented transaction, under the
stated contracts and caller facts, `NewEngine` either returns a non-`nil`
error, and then the Lean rule `verifyScript` fails the spend; or returns
`nil` and an engine with `ownStarted`: once its `version` and `nil`
`stepCallback` fields are given back, it represents the rule's initial state
for the first script (`newEngineContext`, `ExecState.initial [] 0`) with the
concrete tokenizer and extras, and its frame satisfies `NewEngineFrame`. -/
theorem wpNewEngine_policy (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF))
    (hIsSH : IsScriptHashScriptContract (GF := GF))
    (hIsWit : IsWitnessProgramScriptContract (GF := GF))
    (hExtract : ExtractWitnessProgramInfoContract (GF := GF))
    (hEqual : BytesEqualContract (GF := GF))
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (C : TxscriptCrypto.ScriptCryptoContracts GF)
    (K : SighashContracts GF)
    (pk : GoSlice) (pkBytes : List w8) (m tbl : Loc)
    (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (le : encoding.binary.littleEndian) (inp : _root_.BtcLean.TxIn)
    (spent : List _root_.BtcLean.TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) (hagree : FetcherAgrees lookup tx spent)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount =
      (⟨spent, (sint.Z idx).toNat, tx⟩ : _root_.BtcLean.Script.SpendContext).amount.toBitVec)
    (hpol : PolicyOffMinimal flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true) :
    {{ (ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗ isOpcodeTable tbl ∗ FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx spent ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vmp : Loc) (err : GoInterface), RET (PairV #vmp #err);
        (⌜err ≠ interface.nil ∧ ((∃ e, _root_.BtcLean.Script.verifyScript (flagsOf flags)
          ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
          (tx.inputWitness (sint.Z idx).toNat) = .error e) ∨
          NewEnginePolicyRejects flags inp.scriptSig.code.val)⌝ ∨
        ⌜err = interface.nil⌝ ∗ ∃ F, ⌜NewEngineFrame flags inp.scriptSig.code.val pkBytes
            (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) sigCache hashCache idx amount lookup
            tx inp F⌝ ∗
          ownStarted vmp ⟨spent, (sint.Z idx).toNat, tx⟩ F
            (newEngineContext flags ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
              (toU8 pkBytes)) inp.scriptSig.code.val pkBytes : IProp GF) }} := by
  unfold newEngineCall
  wp_start as ⟨#Htx, #Hpk, #Htbl, #Hf, #Hhc, #Hle⟩
  ihave #Htx0 := Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hpklen := ownSlice_len $$ Hpk
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.mp hinp
  have hk : (sint.Z idx).toNat < ins.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [BtcLean.Tx.length_witnesses]; exact hk')⟩
  ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := (sint.Z idx).toNat) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold ownTxIn
  icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
  ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
  ihave %Hsiglen := ownSlice_len $$ Hsig
  have h0 : sint.Z (W64 0) = 0 := rfl
  have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
  have hidxlt : sint.Z idx < sint.Z v.TxIn'.len := by omega
  have hfl : ∀ f : w32, hasFlagBit flags f = decide (flags &&& f = f) := fun _ => rfl
  wp_auto
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; omega
  rw [ite_eq_left ⟨hpos, by omega⟩]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
  · iframe Hins; ipureintro; exact hp
  -- the empty-scripts check
  by_cases hboth : inp.scriptSig.code.val = [] ∧ pkBytes = []
  · have hs0 : vi.SignatureScript'.len = W64 0 := by
      have e : sint.nat vi.SignatureScript'.len = (sint.Z vi.SignatureScript'.len).toNat := rfl
      simp only [hboth.1, TxscriptCrypto.ofU8, List.map_nil, List.length_nil] at Hsiglen
      word
    have hp0 : pk.len = W64 0 := by
      have e : sint.nat pk.len = (sint.Z pk.len).toNat := rfl
      simp only [hboth.2, List.length_nil] at Hpklen
      word
    rw [decide_eq_true hs0]
    wp_auto
    rw [hp0]
    wp_auto
    simp only [txscript.v2.ErrEvalFalse]
    wp_apply wpScriptError
    iapply HΦ
    ileft
    ipureintro
    refine ⟨by simp [interface.mkOk], Or.inl ?_⟩
    rw [hboth.1, show toU8 pkBytes = [] by simp [hboth.2]]
    exact ⟨_, verifyScript_nil_nil _ _ _⟩
  have hnotboth : ¬ (vi.SignatureScript'.len = W64 0 ∧ pk.len = W64 0) := by
    rintro ⟨h1, h2⟩
    have z : sint.nat (W64 0) = 0 := rfl
    have hs := Hsiglen.1
    have hq := Hpklen.1
    rw [h1, z] at hs
    rw [h2, z] at hq
    simp only [TxscriptCrypto.ofU8, List.length_map] at hs
    exact hboth ⟨List.eq_nil_of_length_eq_zero hs, List.eq_nil_of_length_eq_zero hq⟩
  wp_join with [scriptPubKey]
  · rw [decide_eq_false (fun h => hnotboth ⟨Hif, h⟩)]
    wp_auto
    wp_join_done
  ihave ⟨Hvf, HvTx, HvIdx, HvVer, HvB16, HvSC, HvHC, HvPO, HvScr, HvSI, HvOI, HvLCS, HvTok,
    HvSFS, HvD, HvA, HvCS, HvNO, HvWV, HvWP, HvIA, HvTap, HvStep⟩ := Engine_fields vm_ptr _ _ $$ vm
  simp only [txscript.v2.ScriptVerifyCleanStack, txscript.v2.ScriptBip16,
    txscript.v2.ScriptVerifyWitness, txscript.v2.ScriptVerifySigPushOnly,
    txscript.v2.ScriptVerifyMinimalData]
  -- CLEANSTACK: rejected without P2SH and WITNESS; otherwise every value of the
  -- three bits reaches the same continuation.
  by_cases hCSok : hasFlagBit flags (W32 32) = true →
      hasFlagBit flags (W32 1) = true ∨ hasFlagBit flags (W32 4096) = true
  swap
  · have hcs : hasFlagBit flags (W32 32) = true := by
      by_contra h; exact hCSok (fun h' => absurd h' h)
    have hb1 : hasFlagBit flags (W32 1) = false := by
      cases h : hasFlagBit flags (W32 1)
      · rfl
      · exact absurd (fun _ => Or.inl h) hCSok
    have hw1 : hasFlagBit flags (W32 4096) = false := by
      cases h : hasFlagBit flags (W32 4096)
      · rfl
      · exact absurd (fun _ => Or.inr h) hCSok
    wp_apply wpHasFlag vm_ptr _ (W32 32) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hcs]
    wp_auto
    wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hb1]
    wp_auto
    wp_apply wpHasFlag vm_ptr _ (W32 4096) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hw1]
    wp_auto
    simp only [txscript.v2.ErrInvalidFlags]
    wp_apply wpScriptError
    iapply HΦ
    ileft
    ipureintro
    exact ⟨by simp [interface.mkOk], Or.inr (Or.inl ⟨hcs, hb1, hw1⟩)⟩
  wp_apply wpHasFlag vm_ptr _ (W32 32) $$ [Hvf] as Hvf
  · iexact Hvf
  cases hcs : hasFlagBit flags (W32 32)
  on_goal 2 => (
    wp_auto
    wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    cases hb1 : hasFlagBit flags (W32 1)
    on_goal 1 => (
      wp_auto
      wp_apply wpHasFlag vm_ptr _ (W32 4096) $$ [Hvf] as Hvf
      · iexact Hvf
      rw [show hasFlagBit flags (W32 4096) = true from
        (hCSok hcs).resolve_left (by rw [hb1]; decide)]
      wp_auto
      clear hb1)
    on_goal 2 => (
      wp_auto
      clear hb1)
    join_same_goals
    clear hcs)
  on_goal 1 => (
    wp_auto
    clear hcs)
  join_same_goals
  have hsigU : (ofU8 inp.scriptSig.code.val).map UInt8.ofBitVec = inp.scriptSig.code.val :=
    TxscriptCrypto.toU8_ofU8 _
  have hsigL : (ofU8 inp.scriptSig.code.val).length < 2 ^ 31 := by
    simpa [TxscriptCrypto.ofU8] using hsiglen
  -- SIGPUSHONLY: a scriptSig that is not push-only is rejected; otherwise
  -- both flag values reach the same continuation.
  by_cases hSPOok : hasFlagBit flags (W32 1024) = true →
      _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val = true
  swap
  · have hspo : hasFlagBit flags (W32 1024) = true := by
      by_contra h; exact hSPOok (fun h' => absurd h' h)
    have hpo0 : _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val = false := by
      cases h : _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val
      · rfl
      · exact absurd (fun _ => h) hSPOok
    wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hspo]
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
    wp_apply wpIsPushOnlyScript le16 le32 tbl _ _ hsigL $$ [$Htbl $Hsig]
    rw [hsigU, ← isPushOnly_eq_token, hpo0]
    wp_auto
    simp only [txscript.v2.ErrNotPushOnly]
    wp_apply wpScriptError
    iapply HΦ
    ileft
    ipureintro
    exact ⟨by simp [interface.mkOk], Or.inr (Or.inr ⟨hspo, hpo0⟩)⟩
  wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
  · iexact Hvf
  cases hspo : hasFlagBit flags (W32 1024)
  on_goal 2 => (
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
    wp_apply wpIsPushOnlyScript le16 le32 tbl _ _ hsigL $$ [$Htbl $Hsig]
    rw [hsigU, ← isPushOnly_eq_token, hSPOok hspo]
    wp_auto
    clear hspo)
  on_goal 1 => (
    wp_auto
    clear hspo)
  join_same_goals
  by_cases hbad : hasFlagBit flags (W32 1) = true ∧
      _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes) = true ∧
      _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val = false
  · obtain ⟨hb1, hsh, hpo⟩ := hbad
    have hSPO : hasFlagBit flags (W32 1024) = false := by
      cases h : hasFlagBit flags (W32 1024)
      · rfl
      · exact absurd (hSPOok h) (by simp [hpo])
    wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hb1]
    wp_auto
    wp_apply hIsSH pk pkBytes DFrac.discard $$ [$Hpk] as -
    rw [goIsScriptHash_eq, hsh]
    wp_auto
    wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hSPO]
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
    wp_apply wpIsPushOnlyScript le16 le32 tbl _ _ hsigL $$ [$Htbl $Hsig]
    rw [hsigU, ← isPushOnly_eq_token, hpo]
    wp_auto
    simp only [txscript.v2.ErrNotPushOnly]
    wp_apply wpScriptError
    iapply HΦ
    ileft
    ipureintro
    refine ⟨by simp [interface.mkOk], Or.inl ?_⟩
    exact verifyScript_p2sh_notPushOnly hb1 _ _ hsh hpo
  wp_join (iprop(engineField go!"flags" vm_ptr ↦ flags ∗
      engineField go!"bip16" vm_ptr ↦ (hasFlagBit flags (W32 1) &&
        _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)) ∗
      scriptPubKey_ptr ↦ pk ∗ scriptSig_ptr ↦ vi.SignatureScript' : IProp GF))
    at next with [Hvf HvB16 scriptPubKey scriptSig] as ⟨Hvf, HvB16, scriptPubKey, scriptSig⟩
  · wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    cases hb1 : hasFlagBit flags (W32 1)
    · wp_auto
      simp only [Bool.false_and]
      wp_join_done
    · wp_auto
      wp_apply hIsSH pk pkBytes DFrac.discard $$ [$Hpk] as -
      rw [goIsScriptHash_eq]
      cases hsh : _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)
      · wp_auto
        simp only [Bool.and_false]
        wp_join_done
      · wp_auto
        wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
        · iexact Hvf
        cases hSPO : hasFlagBit flags (W32 1024)
        · wp_auto
          rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
          wp_apply wpIsPushOnlyScript le16 le32 tbl _ _ hsigL $$ [$Htbl $Hsig]
          have hpo : _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val = true := by
            by_contra h
            exact hbad ⟨hb1, hsh, by simpa using h⟩
          rw [hsigU, ← isPushOnly_eq_token, hpo]
          wp_auto
          simp only [Bool.and_self]
          wp_join_done
        · wp_auto
          simp only [Bool.and_self]
          wp_join_done
  wp_apply wp_slice_literal [vi.SignatureScript', pk]
  isplitr
  · ipureintro; rfl
  iintro %scrPtr ⟨Hscripts, Hcap⟩
  have hsz : go.arrayLiteralSize
      [KeyedElement none (ElementExpression go.byte.SliceType #vi.SignatureScript'),
        KeyedElement none (ElementExpression go.byte.SliceType #pk)] = 2 := rfl
  simp only [hsz]
  wp_auto
  let L : List (List UInt8) := [inp.scriptSig.code.val, toU8 pkBytes]
  let SL : List GoSlice := [vi.SignatureScript', pk]
  ihave HI : iprop(∃ (n : w64) (cur : GoSlice),
      "i" ∷ i_ptr ↦ n ∗ "scr" ∷ scr_ptr ↦ cur ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 2 ∧ ∀ k s, k < (sint.Z n).toNat → L[k]? = some s →
        s.length ≤ 10000 ∧ (_root_.BtcLean.Script.Token.tokenize s).isSome⌝)
    $$ [i scr]
  · iexists (W64 0), _
    iframe
    ipureintro
    refine ⟨by decide, by decide, fun k s hk => absurd hk (by simp)⟩
  have hfail : ∀ (k : Nat) (s : List UInt8), L[k]? = some s →
      (10000 < s.length ∨ _root_.BtcLean.Script.Token.tokenize s = none) →
      ∃ e, _root_.BtcLean.Script.verifyScript (flagsOf flags)
        ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
        (tx.inputWitness (sint.Z idx).toNat) = .error e := by
    intro k s hk hbad
    rcases k with _ | _ | k
    · simp only [L, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases hbad with h | h
      · exact verifyScript_error_of_scriptSize _ _ _ (Or.inl h)
      · exact verifyScript_error_of_unparsed _ _ _ (Or.inl h)
    · simp only [L, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases hbad with h | h
      · exact verifyScript_error_of_scriptSize _ _ _ (Or.inr h)
      · exact verifyScript_error_of_unparsed _ _ _ (Or.inr h)
    · simp [L] at hk
  wp_for HI
  by_cases live : sint.Z n < sint.Z (W64 2)
  · rw [decide_eq_true live]
    cleanup_bool_decide
    wp_auto
    have h2 : sint.Z (W64 2) = 2 := rfl
    have hn01 : (sint.Z n).toNat = 0 ∨ (sint.Z n).toNat = 1 := by omega
    obtain ⟨sl, bs, hsl, hL⟩ : ∃ sl bs, SL[(sint.Z n).toNat]? = some sl ∧
        L[(sint.Z n).toNat]? = some (toU8 bs) ∧ True := by
      rcases hn01 with h | h
      · refine ⟨vi.SignatureScript', ofU8 inp.scriptSig.code.val, by simp [SL, h], ?_, trivial⟩
        rw [h]; simp only [L, List.getElem?_cons_zero, TxscriptCrypto.toU8_ofU8]
      · exact ⟨pk, pkBytes, by simp [SL, h], by simp [L, h], trivial⟩
    ihave #Hel : (sl ↦*□ bs : IProp GF) $$ []
    · rcases hn01 with h | h
      · simp only [SL, h, List.getElem?_cons_zero, Option.some.injEq] at hsl
        simp only [L, h, List.getElem?_cons_zero, Option.some.injEq] at hL
        subst hsl
        have : bs = ofU8 inp.scriptSig.code.val := by
          rw [← TxscriptCrypto.ofU8_toU8 bs, ← hL.1]
        subst this
        iexact Hsig
      · simp only [SL, h, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hsl
        simp only [L, h, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hL
        subst hsl
        have : bs = pkBytes := by
          rw [← TxscriptCrypto.ofU8_toU8 bs, ← hL.1, TxscriptCrypto.ofU8_toU8]
        subst this
        iexact Hpk
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index _ (sint.Z n) SL (DFrac.own 1) sl Hn.1 $$ [Hscripts] as Hscripts
    · iframe Hscripts; ipureintro; exact hsl
    ihave %Hbslen := ownSlice_len $$ Hel
    have hbsL : (toU8 bs).length = bs.length := by simp [TxscriptCrypto.toU8]
    have h10k : sint.Z (W64 10000) = 10000 := rfl
    have esl : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
    wp_if_destruct
    · simp only [txscript.v2.ErrScriptTooBig]
      wp_apply wpScriptError
      wp_for_post
      iapply HΦ
      ileft
      ipureintro
      refine ⟨by simp [interface.mkOk], Or.inl (hfail _ _ hL.1 (Or.inl (by omega)))⟩
    rw [FuncUnfold.func_unfold (f := txscript.v2.checkScriptParses) (type_args := [])]
    wp_apply wpCheckScriptParses le16 le32 tbl (W16 0) sl bs (by omega) $$ [$Htbl $Hel]
      as %err %Herr
    cases err with
    | ok ei =>
      wp_auto
      wp_for_post
      iapply HΦ
      ileft
      ipureintro
      refine ⟨by simp, Or.inl (hfail _ _ hL.1 (Or.inr ?_))⟩
      have := Herr.not.mp (by simp)
      simpa [TxscriptCrypto.toU8] using this
    | nil =>
      wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
      ipureintro
      refine ⟨by omega, by omega, ?_⟩
      intro k s' hk hs'
      rw [advance] at hk
      by_cases hkn : k < (sint.Z n).toNat
      · exact Hn.2.2 k s' hkn hs'
      · have hkeq : k = (sint.Z n).toNat := by omega
        subst hkeq
        rw [hL.1, Option.some.injEq] at hs'
        subst hs'
        refine ⟨by omega, ?_⟩
        have := (Herr.mp rfl).2
        simpa [TxscriptCrypto.toU8] using this
  · rw [decide_eq_false live]
    cleanup_bool_decide
    have h2 : sint.Z (W64 2) = 2 := rfl
    have hok0 := Hn.2.2 0 _ (by omega) rfl
    have hok1 := Hn.2.2 1 _ (by omega) rfl
    wp_auto
    wp_join (iprop(engineField go!"scriptIdx" vm_ptr ↦
        (if inp.scriptSig.code.val = [] then W64 1 else W64 0) : IProp GF))
      at next with [HvSI] as HvSI
    · by_cases hse : inp.scriptSig.code.val = []
      · have hs0 : vi.SignatureScript'.len = W64 0 := by
          have e : sint.nat vi.SignatureScript'.len = (sint.Z vi.SignatureScript'.len).toNat := rfl
          simp only [hse, TxscriptCrypto.ofU8, List.map_nil, List.length_nil] at Hsiglen
          word
        rw [decide_eq_true hs0]
        wp_auto
        rw [ite_eq_left hse]
        wp_join_done
      · have hs0 : vi.SignatureScript'.len ≠ W64 0 := by
          intro h
          rw [h] at Hsiglen
          apply hse
          have : (ofU8 inp.scriptSig.code.val).length = 0 := by rw [Hsiglen.1]; rfl
          simpa [TxscriptCrypto.ofU8] using this
        rw [decide_eq_false hs0]
        wp_auto
        rw [ite_eq_right hse]
        wp_join_done
    ihave ⟨HdStk, HdMin⟩ := stack_fields _ _ _ $$ HvD
    ihave ⟨HaStk, HaMin⟩ := stack_fields _ _ _ $$ HvA
    -- MINIMALDATA: both stacks' minimal-data flags become the flag bit
    wp_join (iprop(engineField go!"flags" vm_ptr ↦ flags ∗
        structFieldRef txscript.v2.stack go!"verifyMinimalData"
          (engineField go!"dstack" vm_ptr) ↦ hasFlagBit flags (W32 256) ∗
        structFieldRef txscript.v2.stack go!"verifyMinimalData"
          (engineField go!"astack" vm_ptr) ↦ hasFlagBit flags (W32 256) : IProp GF))
      at next with [Hvf HdMin HaMin] as ⟨Hvf, HdMin, HaMin⟩
    · wp_apply wpHasFlag vm_ptr _ (W32 256) $$ [Hvf] as Hvf
      · iexact Hvf
      cases hMD : hasFlagBit flags (W32 256)
      · wp_auto
        wp_join_done
      · wp_auto
        wp_join_done
    wp_apply wp_slice_make3 (V := GoSlice) (W64 0) (W64 1003) ⟨by word, by word⟩
      as %dsl ⟨Hdsl, Hdcap, -⟩
    wp_apply wp_slice_make3 (V := GoSlice) (W64 0) (W64 1000) ⟨by word, by word⟩
      as %asl ⟨Hasl, Hacap, -⟩
    unfold ownWitness
    icases Hwit with ⟨%witems, #Hwitems, %Hwil, -⟩
    ihave %Hwlen := ownSlice_len $$ Hwitems
    have hwin := inputWitness_of_witnesses hw
    have hhasW : (!decide (vi.Witness'.len = W64 0)) =
        !(tx.inputWitness (sint.Z idx).toNat).isEmpty := by
      rw [hwin]
      have e : sint.nat vi.Witness'.len = (sint.Z vi.Witness'.len).toNat := rfl
      by_cases hz : vi.Witness'.len = W64 0
      · rw [hz] at Hwlen
        have : w.val = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [← Hwil, Hwlen.1]; rfl
        simp [hz, this]
      · have : w.val ≠ [] := by
          intro h
          apply hz
          rw [h, List.length_nil] at Hwil
          rw [Hwil] at Hwlen
          word
        cases hwv : w.val with
        | nil => exact absurd hwv this
        | cons a t =>
          have hz' : ¬ vi.Witness'.len = 0#64 := hz
          simp [hz']
    have hsigB : toU8 (ofU8 inp.scriptSig.code.val) = inp.scriptSig.code.val :=
      TxscriptCrypto.toU8_ofU8 _
    have hsig31 : (ofU8 inp.scriptSig.code.val).length < 2 ^ 31 := hsigL
    by_cases hwerr : hasFlagBit flags (W32 4096) = true ∧
        buildOutcome (hasFlagBit flags (W32 1) &&
          _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes))
          inp.scriptSig.code.val (toU8 pkBytes)
          (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) = .error ()
    · have hwerr0 := hwerr
      have hb1t : hasFlagBit flags (W32 1) = true := hwb hwerr.1
      rw [hb1t] at hwerr
      wp_apply wpHasFlag vm_ptr _ (W32 4096) $$ [Hvf] as Hvf
      · iexact Hvf
      rw [hwerr.1]
      wp_auto
      wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
      · iexact Hvf
      rw [hb1t]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z v.TxIn'.len from ⟨hpos, hidxlt⟩)]
      wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
      · iframe Hins; ipureintro; exact hp
      rw [hhasW]
      wp_apply wpBuildWitnessProgram le16 le32 hIsWit hExtract hEqual vm_ptr tbl
        vi.SignatureScript' pk _ pkBytes _ _ _ _ hsig31
        $$ [$Htbl $Hsig $Hpk $HvB16 $HvWV $HvWP] as %err ⟨HvB16, Hw⟩
      rw [hsigB, hwerr.2]
      icases Hw with ⟨%Herr, HvWV, HvWP⟩
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei =>
        wp_auto
        iapply HΦ
        ileft
        ipureintro
        refine ⟨by simp, Or.inl ?_⟩
        exact verifyScript_error_of_buildOutcome hwerr0.1 _ _ hwerr0.2
    have hfw : flagWitness = W32 4096 := rfl
    have hfb : flagBip16 = W32 1 := rfl
    wp_join (iprop(engineField go!"flags" vm_ptr ↦ flags ∗
        engineField go!"bip16" vm_ptr ↦ (hasFlagBit flags (W32 1) &&
          _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)) ∗
        scriptSig_ptr ↦ vi.SignatureScript' ∗ scriptPubKey_ptr ↦ pk ∗
        tx_ptr ↦ m ∗ txIdx_ptr ↦ idx ∗
        ownWitnessFields vm_ptr (recordedProgram flags inp.scriptSig.code.val (toU8 pkBytes)
          (!(tx.inputWitness (sint.Z idx).toNat).isEmpty)) : IProp GF))
      at next with [Hvf HvB16 HvWV HvWP scriptSig scriptPubKey tx txIdx]
      as ⟨Hvf, HvB16, scriptSig, scriptPubKey, tx, txIdx, HvW⟩
    · wp_apply wpHasFlag vm_ptr _ (W32 4096) $$ [Hvf] as Hvf
      · iexact Hvf
      unfold recordedProgram
      rw [hfw, hfb]
      cases hW : hasFlagBit flags (W32 4096)
      · wp_auto
        simp only [Bool.false_eq_true, ite_false, ownWitnessFields]
        wp_join_done
      · have hb1t : hasFlagBit flags (W32 1) = true := hwb hW
        wp_auto
        wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
        · iexact Hvf
        rw [hb1t]
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z v.TxIn'.len from
          ⟨hpos, hidxlt⟩)]
        wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
        · iframe Hins; ipureintro; exact hp
        rw [hhasW]
        wp_apply wpBuildWitnessProgram le16 le32 hIsWit hExtract hEqual vm_ptr
          tbl vi.SignatureScript' pk _ pkBytes _ _ _ _ hsig31
          $$ [$Htbl $Hsig $Hpk $HvB16 $HvWV $HvWP] as %err ⟨HvB16, Hw⟩
        rw [hsigB]
        simp only [ite_true]
        cases ho : buildOutcome (true && _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes))
            inp.scriptSig.code.val (toU8 pkBytes) (!(tx.inputWitness (sint.Z idx).toNat).isEmpty)
          with
        | error u => exact absurd ⟨hW, by rw [hb1t]; exact ho⟩ hwerr
        | ok o =>
          rcases o with _ | ⟨wv, wprog⟩
          · icases Hw with ⟨%Herr, HvWV, HvWP⟩
            subst Herr
            wp_auto
            simp only [ownWitnessFields]
            wp_join_done
          · icases Hw with ⟨%Herr, HvWV, HvWP⟩
            subst Herr
            wp_auto
            simp only [ownWitnessFields]
            wp_join_done
    -- the tokenizer for the first script
    have hsi : sint.Z (if inp.scriptSig.code.val = [] then W64 1 else W64 0) =
        if inp.scriptSig.code.val = [] then 1 else 0 := by split <;> rfl
    rw [hsi, ite_eq_left (show 0 ≤ (if inp.scriptSig.code.val = [] then (1 : Int) else 0) ∧
      (if inp.scriptSig.code.val = [] then (1 : Int) else 0) < sint.Z (W64 2) by split <;> decide)]
    let fsl : GoSlice := if inp.scriptSig.code.val = [] then pk else vi.SignatureScript'
    let fbs : List w8 := if inp.scriptSig.code.val = [] then pkBytes
      else ofU8 inp.scriptSig.code.val
    have hfsl : SL[(if inp.scriptSig.code.val = [] then (1 : Int) else 0).toNat]? = some fsl := by
      simp only [fsl, SL]; split <;> rfl
    wp_apply wp_load_slice_index _ _ SL (DFrac.own 1) fsl (by split <;> decide) $$ [Hscripts]
      as Hscripts
    · iframe Hscripts; ipureintro; exact hfsl
    wp_apply wpMakeScriptTokenizer as %terr %Hterr
    ihave #Hfirst : (fsl ↦*□ fbs : IProp GF) $$ []
    · simp only [fsl, fbs]; split
      · iexact Hpk
      · iexact Hsig
    have hfbsU : toU8 fbs = firstScript inp.scriptSig.code.val (toU8 pkBytes) := by
      simp only [fbs, firstScript]; split
      · rfl
      · exact TxscriptCrypto.toU8_ofU8 _
    have hfbsL : fbs.length < 2 ^ 31 := by
      have : (toU8 fbs).length = fbs.length := by simp [TxscriptCrypto.toU8]
      rw [← this, hfbsU]
      simp only [firstScript]
      have h0' : inp.scriptSig.code.val.length ≤ 10000 := hok0.1
      have h1' : (toU8 pkBytes).length ≤ 10000 := hok1.1
      split <;> omega
    generalize hrec : recordedProgram flags inp.scriptSig.code.val (toU8 pkBytes)
      (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) = rec_
    wp_join (iprop(∃ (po : GoSlice) (hc : Loc) (entries : List (Option _root_.BtcLean.TxOut)),
        engineField go!"prevOuts" vm_ptr ↦ po ∗ engineField go!"hashCache" vm_ptr ↦ hc ∗
        ownPrevOuts po entries ∗ Sig.ownHashCache hc tx spent ∗
        ownWitnessFields vm_ptr rec_ ∗ tx_ptr ↦ m ∗ txIdx_ptr ↦ idx ∗
        hashCache_ptr ↦ hashCache ∗ prevOutFetcher_ptr ↦ interface.ok ii ∗
        ⌜entries = expectedEntries rec_ (decide (hashCache ≠ null)) lookup tx
            (sint.Z idx).toNat inp ∧
          ((rec_ = none ∨ hashCache ≠ null) → hc = hashCache) ∧
          (rec_ ≠ none → hashCache = null → AllResolve lookup tx → hc ≠ null)⌝ : IProp GF))
      at next with [HvPO HvHC HvW tx txIdx hashCache prevOutFetcher]
    · rcases rec_ with _ | ⟨wv, wprog⟩
      · simp only [ownWitnessFields]
        icases HvW with ⟨HvWV, HvWP⟩
        wp_auto
        wp_join_done
        iexists slice.nil, hashCache, []
        iframe
        isplitl []
        · unfold ownPrevOuts
          iexists []
          ihave Hn := ownSlice_nil (V := Loc) (GF := GF) DFrac.discard
          iframe Hn
          simp only [List.zip_nil_left, List.length_nil]
          isplitl []
          · ipureintro; trivial
          · iapply BigSepL.bigSepL_nil.2; itrivial
        iframe Hhc
        ipureintro
        exact ⟨rfl, fun _ => rfl, fun h => absurd rfl h⟩
      · simp only [ownWitnessFields]
        icases HvW with ⟨HvWV, %r, HvWP, #Hr⟩
        ihave %Hrlen := ownSlice_len $$ Hr
        have hpl := program_length_of_recordedProgram hrec
        have hrn : r ≠ slice.nil := by
          intro h
          rw [h] at Hrlen
          have : sint.nat slice.nil.len = 0 := rfl
          simp only [TxscriptCrypto.ofU8, List.length_map] at Hrlen
          omega
        wp_auto
        rw [decide_eq_false hrn]
        simp only [Bool.not_false]
        wp_auto
        ihave #HtxR : (ownMsgTx m tx : IProp GF) $$ []
        · unfold ownMsgTx ownTxIn ownWitness; iexact Htx0
        by_cases hhc : hashCache = null
        · subst hhc
          wp_auto
          wp_apply wpFetchPrevOuts m tx ii lookup $$ [$HtxR $Hf] as %sl Hfetched
          unfold ownFetched
          icases Hfetched with ⟨%ps, #Hps, %Hpsl, #Hpse⟩
          ihave #Hfetched' : (ownPrevOuts sl (inputLookups lookup tx) : IProp GF) $$ []
          · iapply fetched_ownPrevOuts
            unfold ownFetched
            iexists ps
            iframe Hps Hpse
            ipureintro; exact Hpsl
          wp_apply wpPrevOutsResolved m tx sl ps $$ [$HtxR $Hps]
          cases hres : resolvedB tx.body.inputs.val.length ps
          · wp_auto
            wp_join_done
            iexists sl, null, inputLookups lookup tx
            iframe
            iframe Hhc Hfetched' Hr
            ipureintro
            refine ⟨by simp [expectedEntries], fun h => ?_, fun _ _ hall => ?_⟩
            · rcases h with h | h
              · cases h
              · exact absurd rfl h
            · exfalso
              obtain ⟨s', hl', he'⟩ := inputLookups_allResolve lookup tx hall
              have := (fetched_resolved _ ps _ Hpsl.1 Hpsl.2).mpr ⟨s', hl', he'⟩
              rw [hres] at this
              cases this
          · obtain ⟨spent', -, hsp'⟩ :=
              (fetched_resolved _ ps _ Hpsl.1 Hpsl.2).mp hres
            have hall := allPrevOuts_eq_of_agree hagree hspent hsp'
            ihave #HpoAll : (ownPrevOuts sl (allPrevOuts spent) : IProp GF) $$ []
            · rw [← hall]; iexact Hfetched'
            wp_auto
            wp_apply wpNewTxSigHashes C K m tx le sl spent hspent $$ [$HtxR $HpoAll $Hle]
              as %sh ⟨#Hsh, %Hshnn⟩
            wp_join_done
            iexists sl, sh, inputLookups lookup tx
            iframe
            iframe Hfetched' Hr
            isplitl []
            · unfold Sig.ownHashCache
              by_cases hsh : sh = null
              · rw [ite_eq_left hsh]; itrivial
              · rw [ite_eq_right hsh]; iexact Hsh
            ipureintro
            refine ⟨by simp [expectedEntries], fun h => ?_, fun _ _ _ => Hshnn⟩
            rcases h with h | h
            · cases h
            · exact absurd rfl h
        · try wp_auto
          try rw [decide_eq_false hhc]
          try wp_auto
          wp_apply wpFetchInputPrevOut m tx idx ii lookup inp hpos hinp $$ [$HtxR $Hf]
            as %sl Hfetched
          ihave Hfetched' := fetched_ownPrevOuts sl _ $$ Hfetched
          wp_join_done
          iexists sl, hashCache, _
          iframe
          iframe Hhc Hr
          ipureintro
          refine ⟨by simp [expectedEntries, hhc], fun _ => rfl, fun _ h => absurd h hhc⟩
    -- assemble the engine
    iintro ⟨%po, %hc, %entries, HvPO, HvHC, Hpo, #Hhc', HvW, tx, txIdx, hashCache,
        prevOutFetcher, %Hent⟩
    ihave ⟨%wvv, %wsl, %wb, HvWV, HvWP, #Hwb, %Hwrel⟩ := ownWitnessFields_open vm_ptr rec_ $$ HvW
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ HvTx with #HvTx
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ HvIdx with #HvIdx
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ HvIA with #HvIA
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ HvPO with #HvPO
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ HvSC with #HvSC
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ HvHC with #HvHC
    imod ownSlice_persist _ _ _ $$ Hscripts with #Hscripts
    ihave ⟨#HtVer, #HtTxIn, #HtTxOut, #HtLock⟩ := MsgTx_fields _ v _ $$ HvTx
    wp_auto
    iapply HΦ
    iright
    isplitl []
    · ipureintro; rfl
    have hfbsEq : fbs = ofU8 (firstScript inp.scriptSig.code.val (toU8 pkBytes)) := by
      rw [← hfbsU, TxscriptCrypto.ofU8_toU8]
    have hidxN : BitVec.ofNat 64 (sint.Z idx).toNat = idx := by
      have h2 : sint.Z idx = idx.toInt := rfl
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, h2]
      rw [h2] at hpos
      have hc := BitVec.toInt_eq_toNat_cond idx
      have hl := idx.isLt
      split at hc <;> omega
    have hagreeE : PrevOutsAgree entries spent := by
      rw [Hent.1]
      rcases rec_ with _ | ⟨wv', wp'⟩
      · intro i o h; simp [expectedEntries] at h
      · simp only [expectedEntries]
        split
        · exact prevOutsAgree_onlyLookup hinp hagree
        · exact prevOutsAgree_inputLookups hagree
    let md : EngineMode :=
      { flags := flags
        version := W16 0
        bip16 := hasFlagBit flags (W32 1) &&
          _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)
        scriptIdx := if inp.scriptSig.code.val = [] then W64 1 else W64 0
        witnessVersion := wvv
        witnessProgram := wsl
        witnessProgramBytes := wb
        taprootCtx := null
        dstackMinimal := hasFlagBit flags (W32 256)
        astackMinimal := hasFlagBit flags (W32 256) }
    let sv : SigView :=
      { txIdx := idx
        inputAmount := amount
        prevOuts := po
        sigCache := sigCache
        hashCache := hc
        scripts := slice.mk scrPtr (W64 2) (W64 2)
        scriptList := SL
        script := fsl
        scriptBytes := fbs
        annex := slice.nil
        annexBytes := []
        tapLeafHash := zero_val (GoArray w8 32) }
    let lv : LockTimeView :=
      { lockTime := v.LockTime'
        version := v.Version'
        txIdx := idx
        txIns := v.TxIn'
        txInPtrs := ins
        input := p
        sequence := vi.Sequence' }
    let F : EngineFrame TokenizerState ExtrasState :=
      { mode := md
        tok := TokenizerState.init (W16 0) fbs
        extra := { sig := sv, lock := lv, prevOutEntries := entries, annex := none, leaf := none } }
    have hsv : F.mode.sigVersion = .base := by
      have hne : ¬ ((if inp.scriptSig.code.val = [] then W64 1 else W64 0) =
          (if (hasFlagBit flags (W32 1) &&
            _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)) then W64 3
            else W64 2)) := by
        split <;> split <;> decide
      simp only [EngineMode.sigVersion, F, md, ne_eq, not_true_eq_false, ite_false]
      rw [ite_eq_right (fun h => hne h.2)]
    have hne1 : firstScript inp.scriptSig.code.val (toU8 pkBytes) ≠ [] := by
      unfold firstScript
      split
      · rename_i hs
        intro h
        apply hboth
        refine ⟨hs, ?_⟩
        simpa [TxscriptCrypto.toU8] using h
      · assumption
    have hframe : NewEngineFrame flags inp.scriptSig.code.val pkBytes
        (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) sigCache hashCache idx amount lookup
        tx inp F := by
      refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl,
        hok0, hok1, ?_, ?_, hfbsEq, hne1, by rw [hrec]; exact Hent.2.2⟩
      · change (hasFlagBit flags (W32 1) && _) = _
        rw [hfb]
      rotate_left 4
      · intro hb
        change (hasFlagBit flags (W32 1) && _) = true at hb
        rw [Bool.and_eq_true] at hb
        by_contra hpo
        exact hbad ⟨hb.1, hb.2, by simpa using hpo⟩
      · intro hW
        have hW' : hasFlagBit flags (W32 4096) = true := hW
        unfold recordedProgram
        simp only [hW, ↓reduceIte]
        change buildOutcome (hasFlagBit flags flagBip16 &&
          _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)) _ _ _ = _
        split
        · rename_i o ho; rw [ho]
        · rename_i u ho; exact absurd ⟨hW', ho⟩ hwerr
      rotate_left
      · change TokenizerState.init (W16 0) fbs = _
        rw [hfbsEq]
      · change entries = _
        rw [hrec]; exact Hent.1
      · change _ → hc = hashCache
        rw [hrec]; exact Hent.2.1
      rw [hrec]
      have hpl := fun v p (h : rec_ = some (v, p)) =>
        program_length_of_recordedProgram (hrec.trans h)
      rcases rec_ with _ | ⟨v', p'⟩
      · exact ⟨Hwrel.1.2.1, Hwrel.1.1⟩
      · refine ⟨Hwrel.1.1, Hwrel.1.2, fun h => ?_⟩
        have := Hwrel.2 h
        rw [Hwrel.1.2] at this
        have hl := (hpl v' p' rfl).1
        have hp0 : p' = [] := by simpa [TxscriptCrypto.ofU8] using this
        rw [hp0] at hl
        simp at hl
    have hcons : ExtrasConsistent ⟨spent, (sint.Z idx).toNat, tx⟩ F.extra :=
      ⟨hk', hspent, hidxN.symm, rfl, hamount, Hrel.2.1, Hrel.1, ⟨inp, hinp, Hvi.2.symm⟩,
        fun _ h => by cases h⟩
    have hrel : FrameRel (tokenizerRep GF) (extrasRep GF ⟨spent, (sint.Z idx).toNat, tx⟩) F
        (newEngineContext flags ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
          (toU8 pkBytes)) :=
      { flags := rfl, sigVersion := hsv.symm, script := hfbsU.symm,
        dstackMinimal := rfl, checker := ⟨rfl, hcons⟩ }
    icases typedPointsto_not_null_dup _ _ _ $$ HvTok with ⟨HvTok, %Htnn⟩
    iexists F
    isplitl []
    · ipureintro; exact hframe
    unfold ownStarted
    isplitl [HvVer]
    · iExactEq HvVer; rfl
    isplitl [HvStep]
    · iExactEq HvStep; rfl
    isplitr [Hcap]
    swap
    · isplitl [Hcap]
      · iexact Hcap
      isplitl []
      · iexists vi.SignatureScript', pk
        isplitl []
        · ipureintro; rfl
        isplitl []
        · iexact Hsig
        · iexact Hpk
      ipureintro
      exact ⟨Htnn, rfl⟩
    iintro HvVer HvStep
    · unfold ownEngine
      simp only [F, md, _root_.BtcLean.Script.ExecState.initial]
      isplitl [Hvf HvVer HvB16 HvSI HvWV HvWP HvTap]
      · unfold ownMode
        iframe
        iframe Hwb
      simp only [ownDStack, ownAStack, List.map_nil]
      isplitl [HdStk HdMin Hdsl Hdcap]
      · unfold ownStack
        iexists dsl, []
        iframe
        simp only [List.reverse_nil, List.zip_nil_left, List.length_nil]
        isplitl []
        · ipureintro; trivial
        · iapply BigSepL.bigSepL_nil.2; itrivial
      isplitl [HaStk HaMin Hasl Hacap]
      · unfold ownStack
        iexists asl, []
        iframe
        simp only [List.reverse_nil, List.zip_nil_left, List.length_nil]
        isplitl []
        · ipureintro; trivial
        · iapply BigSepL.bigSepL_nil.2; itrivial
      isplitl [HvCS]
      · unfold ownCondStack
        iexists slice.nil, []
        iframe
        ihave Hn := ownSlice_nil (V := w64) (GF := GF) (DFrac.own 1)
        ihave Hnc := ownSliceCap_nil (V := w64) (GF := GF)
        isplitl [Hn]
        · iexact Hn
        isplitl [Hnc]
        · iexact Hnc
        ipureintro
        exact Or.inl ⟨0, rfl, rfl⟩
      isplitl [HvNO]
      · unfold ownNumOps
        iexists _
        iframe
        ipureintro; rfl
      isplitl [HvLCS]
      · unfold ownCodeSep
        simp only [ite_true]
        isplitl
        · iexists _
          iframe
          ipureintro; rfl
        · itrivial
      isplitl []
      · unfold ownTapBudget
        simp only [ite_true]
        itrivial
      isplitl [HvTok]
      · iapply ownTokenizerRep_of
        iapply ownTokenizer_init (tokenizerRef vm_ptr) tbl fsl fbs (W16 0) terr Hterr hfbsL
        iframe Htbl Hfirst
        iexact HvTok
      isplitl
      · simp only [extrasRep]
        unfold ownExtras
        simp only [sv, lv]
        isplitl []
        · unfold ownSigView
          simp only [ite_true]
          iframe HvIdx HvIA HvPO HvSC HvHC Hscripts Hfirst
          ipureintro
          rw [hsi]
          exact ⟨hfsl, trivial⟩
        isplitl [HvScr]
        · iexact HvScr
        isplitl []
        · unfold ownLockTimeView
          iframe HtLock HtVer HvIdx HtTxIn Hins Hseq
          ipureintro; exact ⟨hpos, hp⟩
        isplitl []
        · unfold ownMsgTx ownTxIn ownWitness
          iexists v, ins, outs
          iframe HvTx Hins Houts Hinputs Houtputs
          ipureintro; exact Hrel
        isplitl [Hpo]
        · iexact Hpo
        isplitl []
        · iexact Hhc'
        isplitl []
        · unfold ownTapHashCache
          simp only [ite_true]
          itrivial
        isplitl [HvOI HvSFS HvStep]
        · unfold ownExtrasRest
          simp only [ite_true]
          isplitl [HvOI]
          · iexists _; iexact HvOI
          isplitl [HvSFS]
          · iexact HvSFS
          isplitl [HvStep]
          · iexists _; iexact HvStep
          itrivial
        · ipureintro; exact ⟨hagreeE, fun h => absurd rfl h⟩
      · ipureintro; exact hrel


/-- For an index naming input `inp` of a represented transaction, under the
stated contracts and caller facts and with SIGPUSHONLY and CLEANSTACK clear,
`NewEngine`
either returns a non-`nil` error, and then the Lean rule `verifyScript` fails
the spend; or returns `nil` and an engine with `ownStarted`: once its
`version` and `nil` `stepCallback` fields are given back, it represents the
rule's initial state for the first script (`newEngineContext`,
`ExecState.initial [] 0`) with the concrete tokenizer and extras, and its
frame satisfies `NewEngineFrame`. -/
theorem wpNewEngine (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF))
    (hIsSH : IsScriptHashScriptContract (GF := GF))
    (hIsWit : IsWitnessProgramScriptContract (GF := GF))
    (hExtract : ExtractWitnessProgramInfoContract (GF := GF))
    (hEqual : BytesEqualContract (GF := GF))
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (C : TxscriptCrypto.ScriptCryptoContracts GF)
    (K : SighashContracts GF)
    (pk : GoSlice) (pkBytes : List w8) (m tbl : Loc)
    (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (le : encoding.binary.littleEndian) (inp : _root_.BtcLean.TxIn)
    (spent : List _root_.BtcLean.TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) (hagree : FetcherAgrees lookup tx spent)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount =
      (⟨spent, (sint.Z idx).toNat, tx⟩ : _root_.BtcLean.Script.SpendContext).amount.toBitVec)
    (hpol : PolicyOffMinimal flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (hspo : hasFlagBit flags flagSigPushOnly = false)
    (hcs : hasFlagBit flags flagCleanStack = false) :
    {{ (ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗ isOpcodeTable tbl ∗ FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx spent ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vmp : Loc) (err : GoInterface), RET (PairV #vmp #err);
        (⌜err ≠ interface.nil ∧ ∃ e, _root_.BtcLean.Script.verifyScript (flagsOf flags)
          ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
          (tx.inputWitness (sint.Z idx).toNat) = .error e⌝ ∨
        ⌜err = interface.nil⌝ ∗ ∃ F, ⌜NewEngineFrame flags inp.scriptSig.code.val pkBytes
            (!(tx.inputWitness (sint.Z idx).toNat).isEmpty) sigCache hashCache idx amount lookup
            tx inp F⌝ ∗
          ownStarted vmp ⟨spent, (sint.Z idx).toNat, tx⟩ F
            (newEngineContext flags ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val
              (toU8 pkBytes)) inp.scriptSig.code.val pkBytes : IProp GF) }} := by
  iintro %Φ Hpre HΦ
  iapply (wpNewEngine_policy le16 le32 hIsSH hIsWit hExtract hEqual C K pk pkBytes m tbl tx idx
    flags sigCache hashCache amount ii lookup le inp spent hspent hagree hpos hinp hsiglen
    hamount hpol hwb) $$ [$Hpre]
  inext
  iintro %vmp %err Hpost
  iapply HΦ
  icases Hpost with (%Herr | Hok)
  · ileft
    ipureintro
    refine ⟨Herr.1, ?_⟩
    rcases Herr.2 with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [hcs] at h; cases h
    · rw [hspo] at h; cases h
  · iright
    iexact Hok

end

end Setup
end TxscriptEngine
end Perennial
