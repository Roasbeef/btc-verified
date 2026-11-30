import Txscript.Engine.Sig.Go.TapscriptParse
import Txscript.Engine.Sig.Go.Struct

/-!
  # The tapscript verifier constructors

  `newTaprootSigVerifier(pk, sig, tx, idx, prevOuts, sigCache, hashCache,
  annex)` (`sigvalidate.go`, commit `bfb9708`) calls
  `parseTaprootSigAndPubKey` and, on success, returns a pointer to a fresh
  `taprootSigVerifier` holding its arguments, the 64-byte signature and the
  hash type (`TapRep`). `newBaseTapscriptSigVerifier(pk, sig, vm)` fails on
  an empty key, calls `newTaprootSigVerifier` with the engine's fields for a
  32-byte key and wraps the result in a `sigVerifier` of kind
  `sigVerifierTapscript` (`3`), and for any other key length returns a
  verifier of kind `sigVerifierTapscriptUnknownKey` (`4`) unless the
  DISCOURAGE_UPGRADEABLE_PUBKEYTYPE bit is set. Each returns the outcome of
  its transcription (`TapOutcome`).

  Snapshot bodies unfolded: `newTaprootSigVerifier`,
  `newBaseTapscriptSigVerifier`, `Engine.hasFlag`, `scriptError`.

  Checked claims:
  * `wpNewTaprootSigVerifier`, `wpNewBaseTapscriptSigVerifier`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The engine values a tapscript verifier carries besides the key and the
signature: the transaction pointer, input index, previous outputs, the two
caches and the annex slice. -/
structure TapCtx where
  /-- `&vm.tx`. -/
  tx : Loc
  /-- `vm.txIdx`. -/
  idx : w64
  /-- `vm.prevOuts`. -/
  prevOuts : GoSlice
  /-- `vm.sigCache`. -/
  sigCache : Loc
  /-- `vm.hashCache`. -/
  hashCache : Loc
  /-- `vm.taprootCtx.annex`. -/
  annex : GoSlice

/-- A taproot verifier `t` for the key slice `pkSl`, the signature slice
`sigSl` and the context values `c`: those fields, the hash type `ht` widened,
and, read-only, the 64-byte signature `sig`. -/
noncomputable def TapRep (pkSl sigSl : GoSlice) (c : TapCtx) (t : txscript.v2.taprootSigVerifier)
    (sig : List UInt8) (ht : UInt8) : IProp GF :=
  iprop(⌜t.pkBytes' = pkSl ∧ t.fullSigBytes' = sigSl ∧ t.hashType' = ht.toUInt32.toBitVec ∧
      t.tx' = c.tx ∧ t.inputIndex' = c.idx ∧ t.prevOuts' = c.prevOuts ∧ t.sigCache' = c.sigCache ∧
      t.hashCache' = c.hashCache ∧ t.annex' = c.annex⌝ ∗ t.sigBytes' ↦*□ ofU8 sig)

/-- `TapRep` is persistent. -/
instance TapRep_persistent (pkSl sigSl : GoSlice) (c : TapCtx) (t : txscript.v2.taprootSigVerifier)
    (sig : List UInt8) (ht : UInt8) : Persistent (TapRep (GF := GF) pkSl sigSl c t sig ht) := by
  unfold TapRep; infer_instance

variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]

/-- `newTaprootSigVerifier(pk, raw, tx, idx, prevOuts, sigCache, hashCache,
annex)` returns, when the transcription's parse succeeds, the nil error and a
pointer to a represented verifier; otherwise a non-nil error. -/
theorem wpNewTaprootSigVerifier
    [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
    (C : ScriptCryptoContracts GF) (ops : SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses)
    (pkSl sigSl : GoSlice) (pk raw : List w8) (c : TapCtx) :
    {{ (pkSl ↦*□ pk ∗ sigSl ↦*□ raw : IProp GF) }}
      (App (App (App (App (App (App (App (App
        (Val #(functions txscript.v2.newTaprootSigVerifier [])) (Val #pkSl)) (Val #sigSl))
        (Val #c.tx)) (Val #c.idx)) (Val #c.prevOuts)) (Val #c.sigCache)) (Val #c.hashCache))
        (Val #c.annex))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
        match parseTaprootSigAndPubKey ops (toU8 pk) (toU8 raw) with
        | .ok (sig, h) => ⌜err = interface.nil⌝ ∗
            ∃ t : txscript.v2.taprootSigVerifier, l ↦ t ∗ TapRep pkSl sigSl c t sig h
        | .error _ => ⌜err ≠ interface.nil⌝ }} := by
  wp_start as ⟨#Hpk, #Hsig⟩
  wp_auto
  wp_apply wpParseTaprootSigAndPubKey C ops hP hS pkSl sigSl pk raw as %r %ht %err Hrel
  on_goal 1 => (isplitr; iexact Hpk; iexact Hsig)
  unfold TapParseRel
  rcases hr : parseTaprootSigAndPubKey ops (toU8 pk) (toU8 raw) with e | ⟨sig, h⟩
  · icases Hrel with %Hne
    cases err with
    | nil => exact absurd rfl Hne
    | ok i =>
      wp_auto
      iapply HΦ
      ipureintro; exact Hne
  · icases Hrel with ⟨%Hok, #Hs⟩
    obtain ⟨rfl, rfl⟩ := Hok
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    unfold TapRep
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · iexact Hs

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- The Go outcome of `newBaseTapscriptSigVerifier` against the model's: a
tapscript verifier of kind `3` over the engine `vm` whose taproot part is
represented, an unknown-key verifier of kind `4`, or a non-nil error. -/
noncomputable def TapOutcome (vm : Loc) (pkSl sigSl : GoSlice) (c : TapCtx)
    (r : Except SigError SigVerifier) (v : txscript.v2.sigVerifier) (err : GoInterface) :
    IProp GF :=
  match r with
  | .ok (.tapscript _ sig _ h) => iprop(⌜err = interface.nil ∧ v.kind' = W8 3 ∧ v.vm' = vm⌝ ∗
      TapRep pkSl sigSl c v.taproot' sig h)
  | .ok .tapscriptUnknownKey => iprop(⌜err = interface.nil ∧ v.kind' = W8 4⌝)
  | .ok _ => iprop(False)
  | .error _ => iprop(⌜err ≠ interface.nil⌝)

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]

/-- `newBaseTapscriptSigVerifier(pk, raw, vm)` returns the transcription's
outcome (`TapOutcome`) for every `SigOps` whose Schnorr parse fields are the
contracts' and every `SigEnv` with the engine's flag word, reading the
engine's transaction pointer, input index, previous outputs, caches and the
taproot context's annex (module header). -/
theorem wpNewBaseTapscriptSigVerifier
    [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
    [FuncUnfold txscript.v2.newBaseTapscriptSigVerifier []
      txscript.v2.newBaseTapscriptSigVerifier.impl]
    (C : ScriptCryptoContracts GF) (ops : SigOps) (env : SigEnv)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses)
    (vm : Loc) (w : w32) (hw : env.flags = w) (tc : Loc) (c : TapCtx)
    (hc : c.tx = engineField go!"tx" vm)
    (pkSl sigSl : GoSlice) (pk raw : List w8) :
    {{ (engineField go!"flags" vm ↦ w ∗ engineField go!"taprootCtx" vm ↦ tc ∗
        engineField go!"txIdx" vm ↦□ c.idx ∗ engineField go!"prevOuts" vm ↦□ c.prevOuts ∗
        engineField go!"sigCache" vm ↦□ c.sigCache ∗
        engineField go!"hashCache" vm ↦□ c.hashCache ∗ tapField go!"annex" tc ↦□ c.annex ∗
        pkSl ↦*□ pk ∗ sigSl ↦*□ raw : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.newBaseTapscriptSigVerifier [])) (Val #pkSl))
        (Val #sigSl)) (Val #vm))
    {{ (v : txscript.v2.sigVerifier) (err : GoInterface), RET (PairV #v #err);
        engineField go!"flags" vm ↦ w ∗ engineField go!"taprootCtx" vm ↦ tc ∗
        TapOutcome vm pkSl sigSl c (newBaseTapscriptSigVerifier ops env (toU8 pk) (toU8 raw))
          v err }} := by
  wp_start as ⟨Hf, Htc, #Hidx, #Hpo, #Hsc, #Hhc, #Han, #Hpk, #Hsig⟩
  ihave %Hlen := ownSlice_len $$ Hpk
  have e0 : pkSl.len = W64 0 ↔ pk.length = 0 := sliceLen_eq_iff Hlen 0 (by norm_num)
  have e32 : pkSl.len = W64 32 ↔ pk.length = 32 := sliceLen_eq_iff Hlen 32 (by norm_num)
  unfold newBaseTapscriptSigVerifier
  simp only [TxscriptCrypto.length_toU8]
  wp_auto
  wp_if_destruct
  · simp only [e0.mp Hif, ↓reduceIte]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    simp only [TapOutcome]
    ipureintro; simp [interface.mkOk]
  have hn0 : ¬ pk.length = 0 := fun h => Hif (e0.mpr h)
  simp only [hn0, ↓reduceIte]
  wp_if_destruct
  · simp only [e32.mp Hif, ↓reduceIte]
    rw [← hc]
    wp_apply wpNewTaprootSigVerifier C ops hP hS pkSl sigSl pk raw c as %l %err Hout
    on_goal 1 => (isplitr; iexact Hpk; iexact Hsig)
    rcases hr : parseTaprootSigAndPubKey ops (toU8 pk) (toU8 raw) with e | ⟨sig, h⟩
    · icases Hout with %Hne
      cases err with
      | nil => exact absurd rfl Hne
      | ok i =>
        wp_auto
        iapply HΦ
        iframe
        simp only [TapOutcome, bind, Except.bind]
        ipureintro; exact Hne
    · icases Hout with ⟨%He, %t, Hl, #Hrep⟩
      subst He
      wp_auto
      iapply HΦ
      iframe
      simp only [TapOutcome, bind, Except.bind]
      isplitr
      · ipureintro; simp
      · iexact Hrep
  have hn32 : ¬ pk.length = 32 := fun h => Hif (e32.mpr h)
  simp only [hn32, ↓reduceIte, txscript.v2.ScriptVerifyDiscourageUpgradeablePubkeyType]
  wp_apply wpHasFlag vm w (W32 524288) $$ [$Hf] as Hf
  rw [show env.hasFlag flagDiscourageUpgradeablePubkeyType = hasFlagBit w (W32 524288) by
    rw [← hw]; rfl]
  cases hasFlagBit w (W32 524288)
  · wp_auto
    iapply HΦ
    iframe
    simp only [TapOutcome, Bool.false_eq_true, ↓reduceIte]
    ipureintro; simp
  · wp_auto
    wp_apply wpScriptError
    iapply HΦ
    iframe
    simp only [TapOutcome, ↓reduceIte]
    ipureintro; simp [interface.mkOk]

end

end Sig
end TxscriptEngine
end Perennial
