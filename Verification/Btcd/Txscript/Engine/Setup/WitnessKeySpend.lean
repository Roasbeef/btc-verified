import Txscript.Taproot.KeySpend
import Txscript.Engine.Setup.WitnessContracts

/-!
  # The Taproot key path: `verifyTaprootKeySpend`

  `verifyTaprootKeySpend(witnessProgram, rawSig, tx, idx, prevOuts,
  hashCache, sigCache)` (`taproot_verify.go`, fork commit `47c2e87`) reads
  the annex of input `idx`'s witness (`isAnnexedWitness`, `extractAnnex`),
  builds the key-path verifier with `newTaprootSigVerifier` from the program
  as key, and returns `nil` exactly when its `Verify()` reports a valid
  signature.

  `keySpendVerdict` is that verdict on the Lean side: the fork's signature
  parse (`parseTaprootSigAndPubKey`) followed by `keySpendResult`, the BIP340
  verdict over `Sighash.taproot` with the witness's annex
  (`Taproot.annex?`) and no extension.

  Snapshot bodies unfolded: `verifyTaprootKeySpend` (`TaprootVerify.lean`);
  through their triples `newTaprootSigVerifier`
  (`wpNewTaprootSigVerifier`), `taprootSigVerifier.Verify`
  (`wpTaprootSigVerifierVerify`), `scriptError`. Assumed: the annex
  contracts of `WitnessContracts.lean`, and what those two triples assume.

  Checked claims:
  * `wpVerifyTaprootKeySpend`: the wrapper returns the `nil` error exactly
    when `keySpendVerdict` holds.
  * `wpVerifyTaprootKeySpend_any`: with a cache that may be `nil` and
    previous outputs that need not be resolved, the wrapper returns the
    `nil` error only when `keySpendVerdict` holds (an unresolved read gives
    `ErrTaprootSigInvalid`).
  * `keySpendVerdict_eq`: with the fork's parse checks instantiated by the
    Lean ones, `keySpendVerdict` is the rule's `checkSchnorrSignature`
    (annex, no extension) succeeding, the check the rule's `verifyTaproot`
    makes on a one-element witness.
  * `ownWitness_items`, `ownMsgTx_witness`: a represented witness stack is a
    slice of its elements' bytes, reached through the transaction's input.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptEngine.Sig TxscriptTaproot

namespace TxscriptEngine
namespace Setup

/-- The key-path verdict on the Lean side: the fork's parse of the signature
under the key, then `keySpendResult` with the annex `annex`. -/
def keySpendVerdict (ops : SigOps) (spent : List _root_.BtcLean.TxOut)
    (tx : _root_.BtcLean.Tx) (idx : Nat) (annex : Option (List UInt8))
    (pk raw : List UInt8) : Bool :=
  match parseTaprootSigAndPubKey ops pk raw with
  | .ok (sig, ht) => (keySpendResult spent tx idx ht annex pk sig).sigValid
  | .error _ => false

/-- With the fork's parse checks instantiated by the Lean ones, the key-path
verdict is the rule's `checkSchnorrSignature` of the signature under the
key, with the annex and no extension, succeeding. -/
theorem keySpendVerdict_eq (ops : SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (sc : _root_.BtcLean.Script.SpendContext) (annex : Option (List UInt8))
    (pk raw : List UInt8) :
    keySpendVerdict ops sc.spentOutputs sc.tx sc.index annex pk raw =
      (match sc.checkSchnorrSignature annex Option.none raw pk with
        | .ok () => true
        | .error _ => false) := by
  open _root_.BtcLean.Secp256k1 in
  have hv : ∀ m b, Schnorr.verify pk m b = true →
      (parseXOnly pk).isSome = true ∧
        _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses b = true := fun m b h =>
    ⟨_root_.BtcLean.Btcd.ScriptCrypto.parseXOnly_isSome_of_verify h,
      _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses_of_verify h⟩
  open _root_.BtcLean.Secp256k1 in
  have hnx : (parseXOnly pk).isSome = false → ∀ m b, Schnorr.verify pk m b = false :=
    fun hx m b => Bool.eq_false_iff.mpr fun h => by simp [(hv m b h).1] at hx
  open _root_.BtcLean.Secp256k1 in
  have hnp : ∀ b, _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses b = false →
      ∀ m, Schnorr.verify pk m b = false :=
    fun b hp m => Bool.eq_false_iff.mpr fun h => by simp [(hv m b h).2] at hp
  -- The rule side, for a hash type and a body that cannot verify.
  have hrule : ∀ (ht : UInt8) (b : List UInt8),
      (∀ m, _root_.BtcLean.Secp256k1.Schnorr.verify pk m b = false) →
      (match sc.verifySchnorrWith annex Option.none pk ht b with
        | .ok () => true
        | .error _ => false) = false := by
    intro ht b hb
    unfold _root_.BtcLean.Script.SpendContext.verifySchnorrWith
    cases _root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht annex
      Option.none <;> simp [hb]
  -- The two sides agree once both parse checks pass.
  have hboth : ∀ (ht : UInt8) (b : List UInt8),
      (match sc.verifySchnorrWith annex Option.none pk ht b with
        | .ok () => true
        | .error _ => false) =
      (keySpendResult sc.spentOutputs sc.tx sc.index ht annex pk b).sigValid := by
    intro ht b
    unfold _root_.BtcLean.Script.SpendContext.verifySchnorrWith keySpendResult
    cases _root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht annex
      Option.none with
    | none => rfl
    | some sh =>
      simp only
      cases _root_.BtcLean.Secp256k1.Schnorr.verify pk sh.bytes b <;> rfl
  unfold keySpendVerdict parseTaprootSigAndPubKey
    _root_.BtcLean.Script.SpendContext.checkSchnorrSignature
  rw [hP, hS]
  by_cases h64 : raw.length = 64
  · simp only [h64, ↓reduceIte]
    by_cases hx : (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome = true
    · by_cases hp : _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses raw = true
      · simp only [hx, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (hboth 0 raw).symm
      · rw [Bool.not_eq_true] at hp
        simp only [hx, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact (hrule 0 raw (hnp raw hp)).symm
    · rw [Bool.not_eq_true] at hx
      simp only [hx, Bool.not_false, ↓reduceIte]
      exact (hrule 0 raw (fun m => hnx hx m raw)).symm
  · simp only [h64, ↓reduceIte]
    by_cases h65 : raw.length = 65
    · have hlast : raw.getLast? = some (raw.getD 64 0) := by
        rw [List.getLast?_eq_getElem?, h65, List.getD_eq_getElem?_getD]
        have : 64 < raw.length := by omega
        simp [List.getElem?_eq_getElem this]
      have hdrop : raw.dropLast = raw.take 64 := by
        rw [List.dropLast_eq_take, h65]
      simp only [h65, ↓reduceIte, true_and, hlast, hdrop, Option.some.injEq, Option.getD_some]
      by_cases hg : raw.getD 64 0 = 0
      · simp only [hg, ↓reduceIte, ne_eq, not_true_eq_false]
        cases (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome <;> rfl
      · simp only [hg, ↓reduceIte, ne_eq, not_false_eq_true]
        by_cases hx : (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome = true
        · by_cases hp :
              _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses (raw.take 64) = true
          · simp only [hx, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact (hboth _ _).symm
          · rw [Bool.not_eq_true] at hp
            simp only [hx, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            exact (hrule _ _ (hnp _ hp)).symm
        · rw [Bool.not_eq_true] at hx
          simp only [hx, Bool.not_false, ↓reduceIte]
          exact (hrule _ _ (fun m => hnx hx m _)).symm
    · simp only [h65, ↓reduceIte, false_and]
      cases (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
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

variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]

/-- A represented witness stack is a slice of its elements' bytes. -/
theorem ownWitness_items (sl : GoSlice) (wit : _root_.BtcLean.WitnessStack) :
    TxscriptSighash.ownWitness (GF := GF) sl wit ⊢
      ownWitnessItems sl (wit.val.map (·.val)) := by
  unfold TxscriptSighash.ownWitness ownWitnessItems
  iintro ⟨%items, #Hsl, %Hl, #H⟩
  iexists items
  iframe Hsl
  isplitr
  · ipureintro; simp [Hl]
  ihave #H' := BigSepL.bigSepL_forall_intro $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  obtain ⟨y, z⟩ := x
  obtain ⟨hy, hz⟩ := List.getElem?_zip_eq_some.mp hx
  simp only [List.getElem?_map] at hz
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz
  iapply H' $$ %k %(y, e)
  ipureintro
  exact List.getElem?_zip_eq_some.mpr ⟨hy, he⟩

/-- The witness of input `k` of a represented transaction, as the code reaches
it: `m.TxIn` holds a slice whose entry `k` is a `*TxIn` whose `Witness` field
holds a slice of the witness elements' bytes. -/
theorem ownMsgTx_witness (m : Loc) (tx : _root_.BtcLean.Tx) (k : Nat)
    (inp : _root_.BtcLean.TxIn) (w : _root_.BtcLean.WitnessStack)
    (hinp : tx.body.inputs.val[k]? = some inp) (hw : tx.witnesses[k]? = some w) :
    TxscriptSighash.ownMsgTx (GF := GF) m tx ⊢
      ∃ (ts : GoSlice) (ins : List Loc) (p : Loc) (ws : GoSlice),
        structFieldRef wire.v2.MsgTx go!"TxIn" m ↦□ ts ∗ ts ↦*□ ins ∗
        ⌜ins[k]? = some p ∧ ins.length = tx.body.inputs.val.length⌝ ∗
        structFieldRef wire.v2.TxIn go!"Witness" p ↦□ ws ∗
        ownWitnessItems ws (w.val.map (·.val)) := by
  unfold TxscriptSighash.ownMsgTx
  iintro ⟨%v, %ins, %outs', #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := TxscriptSighash.MsgTx_fields m v _ $$ Hm
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.mp hinp
  have hk : k < ins.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, ins[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
  ihave Hinp := BigSepL.bigSepL_lookup
    (Φ := fun _ x => (TxscriptSighash.ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := k) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold TxscriptSighash.ownTxIn
  icases Hinp with ⟨%vi, #Hp, #HsigF, #Hwit, %Hvi⟩
  ihave ⟨#Hprev, #HsigF', #HwitF, #Hseq⟩ := TxscriptSighash.TxIn_fields p vi _ $$ Hp
  ihave #Hitems := ownWitness_items vi.Witness' w $$ Hwit
  iexists v.TxIn', ins, p, vi.Witness'
  isplitr
  · iexact HtxIn
  isplitr
  · iexact Hins
  isplitr
  · ipureintro; exact ⟨hp, Hrel.2.2.1⟩
  isplitr
  · iexact HwitF
  iexact Hitems

attribute [-instance] go.SliceSemantics.composite_literal_slice in
open Classical in
/-- For a represented transaction whose input `idx` (non-negative) has
witness `w`, read-only key and signature slices, a cache that is `nil` or
holds the BIP341 sub-hashes, one spent output per input and previous-output
entries that need not be resolved (agreeing with the spent outputs where
they are), `verifyTaprootKeySpend` returns the `nil` error only when
`keySpendVerdict` holds for the witness's annex. -/
theorem wpVerifyTaprootKeySpend_any
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (hIsAnn : IsAnnexedWitnessContract (GF := GF)) (hExtAnn : ExtractAnnexContract (GF := GF))
    (ops : SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (pkSl sigSl : GoSlice) (pk raw : List w8) (m : Loc) (tx : _root_.BtcLean.Tx)
    (idx : w64) (prevOuts : GoSlice) (outs : List (Option _root_.BtcLean.TxOut))
    (sigCache hashCache : Loc) (spent : List _root_.BtcLean.TxOut)
    (inp : _root_.BtcLean.TxIn) (w : _root_.BtcLean.WitnessStack)
    (hidx : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hw : tx.witnesses[(sint.Z idx).toNat]? = some w)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hag : (sint.Z idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z idx).toNat]? = some (some o) → spent[(sint.Z idx).toNat]? = some o) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ raw ∗
        (⌜hashCache = null⌝ ∨ TxscriptSighash.sigHashesV1 hashCache tx.body spent) ∗
        TxscriptSighash.ownPrevOuts prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val #(functions txscript.v2.verifyTaprootKeySpend [])) (Val #pkSl)) (Val #sigSl))
        (Val #m)) (Val #idx)) (Val #prevOuts)) (Val #hashCache)) (Val #sigCache))
    {{ (err : GoInterface), RET #err;
        ⌜err = interface.nil → keySpendVerdict ops spent tx (sint.Z idx).toNat
          (_root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val))) (toU8 pk)
          (toU8 raw)⌝ }} := by
  wp_start as ⟨#Htx, #Hpk, #Hsig, #Hsh, #Hpo, #Hg, #Htg⟩
  ihave ⟨%ts, %ins, %p, %ws, #HtxIn, #Hins, %Hin, #HwitF, #Hitems⟩ :=
    ownMsgTx_witness m tx (sint.Z idx).toNat inp w hinp hw $$ Htx
  ihave %Hlen := ownSlice_len $$ Hins
  have e2 : sint.nat ts.len = (sint.Z ts.len).toNat := rfl
  have hlt : sint.Z idx < sint.Z ts.len := by
    have := (List.getElem?_eq_some_iff.mp hinp).1
    omega
  wp_auto
  rw [ite_eq_left ⟨hidx, hlt⟩]
  wp_apply wp_load_slice_index ts (sint.Z idx) ins DFrac.discard p hidx $$ [] as -
  · iframe Hins; ipureintro; exact Hin.1
  wp_apply hIsAnn ws (w.val.map (·.val)) $$ [$Hitems]
  generalize hga : goIsAnnexed (w.val.map (·.val)) = ga
  wp_join (iprop(∃ (a : GoSlice) (ab : List w8),
      witness_ptr ↦ ws ∗ annex_ptr ↦ a ∗ a ↦*□ ab ∗
      ⌜(if a = slice.nil then Option.none else some (toU8 ab)) =
        _root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val))⌝))
    with [witness annex] as ⟨%a, %ab, witness, annex, #Hab, %Hann⟩
  · have hnone :
        _root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val)) = Option.none := by
      have := goIsAnnexed_eq (w.val.map (·.val))
      rw [hga] at this
      exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; decide)
    ihave Hnil := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
    iexists slice.nil, []
    isplitl [witness]
    · iexact witness
    isplitl [annex]
    · iExactEq annex; rfl
    isplitr
    · iexact Hnil
    ipureintro
    simp only [↓reduceIte]
    exact hnone.symm
  · obtain ⟨a', ha'⟩ : ∃ a', _root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val)) =
        some a' := by
      have := goIsAnnexed_eq (w.val.map (·.val))
      rw [hga] at this
      exact Option.isSome_iff_exists.mp this.symm
    obtain ⟨-, hlast, hhead⟩ :=
      (_root_.BtcLean.Script.Taproot.annex?_eq_some_iff _ a').mp ha'
    wp_apply hExtAnn ws (w.val.map (·.val)) a' hga hlast $$ [$Hitems] as %r #Hr
    ihave %Hrlen := ownSlice_len $$ Hr
    isplitr
    · ipureintro; rfl
    iexists r, ofU8 a'
    iframe
    isplitr
    · iexact Hr
    ipureintro
    have hne : r ≠ slice.nil := by
      intro h
      rw [h] at Hrlen
      have : a' ≠ [] := by rintro rfl; simp at hhead
      have hz : sint.nat slice.nil.len = 0 := rfl
      simp only [TxscriptCrypto.ofU8, List.length_map, hz] at Hrlen
      exact this (List.eq_nil_of_length_eq_zero Hrlen.1)
    rw [ite_eq_right hne, ha', TxscriptCrypto.toU8_ofU8]
  wp_apply wpNewTaprootSigVerifier C ops hP hS pkSl sigSl pk raw
    ⟨m, idx, prevOuts, sigCache, hashCache, a⟩ $$ [$Hpk $Hsig] as %l %err Hrel
  unfold keySpendVerdict
  rcases hparse : parseTaprootSigAndPubKey ops (toU8 pk) (toU8 raw) with e | ⟨sig, ht⟩
  · icases Hrel with %Hne
    cases err with
    | nil => exact absurd rfl Hne
    | ok i =>
      wp_auto
      iapply HΦ
      ipureintro
      simp
  · icases Hrel with ⟨%Hok, %t, Ht, #Hrep⟩
    subst Hok
    wp_auto
    wp_apply wpTaprootSigVerifierVerify_any D T C K l t pkSl sigSl pk
      ⟨m, idx, prevOuts, sigCache, hashCache, a⟩ sig ht ab tx spent outs hidx hspent hag
      $$ [$Ht $Hrep $Hpk $Hab $Hsh $Htx $Hpo $Hg $Htg] as Ht
    rw [Hann]
    dsimp only
    cases hv : (if TxscriptSighash.TapReady hashCache outs tx.body.inputs.val.length
        (sint.Z idx).toNat ht then keySpendResult spent tx (sint.Z idx).toNat ht
        (_root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val))) (toU8 pk) sig
      else ⟨false, false⟩).sigValid
    · wp_auto
      simp only [txscript.v2.ErrTaprootSigInvalid]
      wp_apply wpScriptError
      iapply HΦ
      ipureintro
      intro h
      simp [interface.mkOk] at h
    · wp_auto
      iapply HΦ
      ipureintro
      intro _
      by_cases hR : TxscriptSighash.TapReady hashCache outs tx.body.inputs.val.length
          (sint.Z idx).toNat ht
      · simp only [hR, ↓reduceIte] at hv
        simpa using hv
      · simp only [hR, ↓reduceIte] at hv
        cases hv


attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- For a represented transaction whose input `idx` (non-negative) has
witness `w`, read-only key and signature slices, the BIP341 sub-hashes in the
cache, one spent output per input and `prevOuts` holding the signed input's
spent output, `verifyTaprootKeySpend` returns the `nil` error exactly when
`keySpendVerdict` holds for the witness's annex. -/
theorem wpVerifyTaprootKeySpend
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (hIsAnn : IsAnnexedWitnessContract (GF := GF)) (hExtAnn : ExtractAnnexContract (GF := GF))
    (ops : SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (pkSl sigSl : GoSlice) (pk raw : List w8) (m : Loc) (tx : _root_.BtcLean.Tx)
    (idx : w64) (prevOuts : GoSlice) (outs : List (Option _root_.BtcLean.TxOut))
    (sigCache hashCache : Loc) (spent : List _root_.BtcLean.TxOut)
    (inp : _root_.BtcLean.TxIn) (w : _root_.BtcLean.WitnessStack)
    (hidx : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hw : tx.witnesses[(sint.Z idx).toNat]? = some w)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z idx).toNat]? = some o →
      outs[(sint.Z idx).toNat]? = some (some o)) :
    {{ (TxscriptSighash.ownMsgTx m tx ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ raw ∗
        TxscriptSighash.sigHashesV1 hashCache tx.body spent ∗
        TxscriptSighash.ownPrevOuts prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val #(functions txscript.v2.verifyTaprootKeySpend [])) (Val #pkSl)) (Val #sigSl))
        (Val #m)) (Val #idx)) (Val #prevOuts)) (Val #hashCache)) (Val #sigCache))
    {{ (err : GoInterface), RET #err;
        ⌜err = interface.nil ↔ keySpendVerdict ops spent tx (sint.Z idx).toNat
          (_root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val))) (toU8 pk)
          (toU8 raw)⌝ }} := by
  wp_start as ⟨#Htx, #Hpk, #Hsig, Hsh, #Hpo, #Hg, #Htg⟩
  ihave ⟨%ts, %ins, %p, %ws, #HtxIn, #Hins, %Hin, #HwitF, #Hitems⟩ :=
    ownMsgTx_witness m tx (sint.Z idx).toNat inp w hinp hw $$ Htx
  ihave %Hlen := ownSlice_len $$ Hins
  have e2 : sint.nat ts.len = (sint.Z ts.len).toNat := rfl
  have hlt : sint.Z idx < sint.Z ts.len := by
    have := (List.getElem?_eq_some_iff.mp hinp).1
    omega
  wp_auto
  rw [ite_eq_left ⟨hidx, hlt⟩]
  wp_apply wp_load_slice_index ts (sint.Z idx) ins DFrac.discard p hidx $$ [] as -
  · iframe Hins; ipureintro; exact Hin.1
  wp_apply hIsAnn ws (w.val.map (·.val)) $$ [$Hitems]
  generalize hga : goIsAnnexed (w.val.map (·.val)) = ga
  wp_join (iprop(∃ (a : GoSlice) (ab : List w8),
      witness_ptr ↦ ws ∗ annex_ptr ↦ a ∗ a ↦*□ ab ∗
      ⌜(if a = slice.nil then Option.none else some (toU8 ab)) =
        _root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val))⌝))
    with [witness annex] as ⟨%a, %ab, witness, annex, #Hab, %Hann⟩
  · have hnone :
        _root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val)) = Option.none := by
      have := goIsAnnexed_eq (w.val.map (·.val))
      rw [hga] at this
      exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; decide)
    ihave Hnil := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
    iexists slice.nil, []
    isplitl [witness]
    · iexact witness
    isplitl [annex]
    · iExactEq annex; rfl
    isplitr
    · iexact Hnil
    ipureintro
    simp only [↓reduceIte]
    exact hnone.symm
  · obtain ⟨a', ha'⟩ : ∃ a', _root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val)) =
        some a' := by
      have := goIsAnnexed_eq (w.val.map (·.val))
      rw [hga] at this
      exact Option.isSome_iff_exists.mp this.symm
    obtain ⟨-, hlast, hhead⟩ :=
      (_root_.BtcLean.Script.Taproot.annex?_eq_some_iff _ a').mp ha'
    wp_apply hExtAnn ws (w.val.map (·.val)) a' hga hlast $$ [$Hitems] as %r #Hr
    ihave %Hrlen := ownSlice_len $$ Hr
    isplitr
    · ipureintro; rfl
    iexists r, ofU8 a'
    iframe
    isplitr
    · iexact Hr
    ipureintro
    have hne : r ≠ slice.nil := by
      intro h
      rw [h] at Hrlen
      have : a' ≠ [] := by rintro rfl; simp at hhead
      have hz : sint.nat slice.nil.len = 0 := rfl
      simp only [TxscriptCrypto.ofU8, List.length_map, hz] at Hrlen
      exact this (List.eq_nil_of_length_eq_zero Hrlen.1)
    rw [ite_eq_right hne, ha', TxscriptCrypto.toU8_ofU8]
  wp_apply wpNewTaprootSigVerifier C ops hP hS pkSl sigSl pk raw
    ⟨m, idx, prevOuts, sigCache, hashCache, a⟩ $$ [$Hpk $Hsig] as %l %err Hrel
  unfold keySpendVerdict
  rcases hparse : parseTaprootSigAndPubKey ops (toU8 pk) (toU8 raw) with e | ⟨sig, ht⟩
  · icases Hrel with %Hne
    cases err with
    | nil => exact absurd rfl Hne
    | ok i =>
      wp_auto
      iapply HΦ
      ipureintro
      simp
  · icases Hrel with ⟨%Hok, %t, Ht, #Hrep⟩
    subst Hok
    wp_auto
    wp_apply wpTaprootSigVerifierVerify D T C K l t pkSl sigSl pk
      ⟨m, idx, prevOuts, sigCache, hashCache, a⟩ sig ht ab tx spent outs hidx hspent hprev
      $$ [$Ht $Hrep $Hpk $Hab $Hsh $Htx $Hpo $Hg $Htg] as Ht
    rw [Hann]
    dsimp only
    cases hv : (keySpendResult spent tx (sint.Z idx).toNat ht
        (_root_.BtcLean.Script.Taproot.annex? (w.val.map (·.val))) (toU8 pk) sig).sigValid
    · wp_auto
      simp only [txscript.v2.ErrTaprootSigInvalid]
      wp_apply wpScriptError
      iapply HΦ
      ipureintro
      simp [interface.mkOk]
    · wp_auto
      iapply HΦ
      ipureintro
      simp

end

end Setup
end TxscriptEngine
end Perennial
