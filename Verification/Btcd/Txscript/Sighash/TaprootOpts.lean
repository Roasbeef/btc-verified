import Txscript.Sighash.NewTxSigHashes

/-!
  # The Taproot signature-hash options

  `calcTaprootSignatureHashRaw` takes its annex and its BIP342 extension as
  functional options (`sighash.go`): `defaultTaprootSighashOptions` returns a
  zero `taprootSigHashOptions`, each option is a closure that updates it, and
  `writeDigestExtensions` appends the extension it describes.

  * `WithAnnex(annex)` sets `annexHash` to `chainhash.HashB` of the
    CompactSize-prefixed annex, a fresh non-`nil` 32-byte slice: BIP341's
    `sha_annex`.
  * `WithBaseTapscriptVersion(codeSepPos, tapLeafHash)` sets `extFlag = 1`,
    the leaf hash, key version 0 and the code-separator position.

  `TapOpts` is the Lean view of the options: the annex (its bytes, if any) and
  the BIP342 extension (if any), the two arguments of `Sighash.taproot`.
  `ownTapOpts o opts` relates an options struct at `o` to it: no annex is a
  `nil` `annexHash`, an annex a non-`nil` slice holding `sha_annex`; no
  extension is `extFlag = 0`, an extension `extFlag = 1` with the three fields.
  `tapOptSpec f upd` says that calling the closure `f` on represented options
  `opts` leaves them representing `upd opts`.

  Checked claims:
  * `wpDefaultTaprootSighashOptions`: the default options represent no annex
    and no extension.
  * `wpWithAnnex`, `wpWithBaseTapscriptVersion`: the two option constructors
    return closures that set the annex, resp. the extension.
  * `wpWriteDigestExtensions`: appends nothing without an extension and the
    37 bytes `ScriptPathExtension.encode` with one.
  * `wpIsValidTaprootSigHash`: for a hash type below 256, the result is
    `Taproot.isValidHashType` of its byte.
  * `wpHashB`: `chainhash.HashB` returns a fresh non-`nil` slice holding the
    SHA-256 of its input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

/-- The Lean view of the Taproot signature-hash options: the annex, with its
leading `0x50`, if the input has one, and the BIP342 extension for a
Tapscript signature. -/
structure TapOpts where
  /-- The annex, if any. -/
  annex : Option (List UInt8)
  /-- The BIP342 signature-message extension, if any. -/
  ext : Option Script.Sighash.ScriptPathExtension

/-- No annex and no extension: what `defaultTaprootSighashOptions` returns. -/
def TapOpts.default : TapOpts := ⟨none, none⟩

/-- The options after applying, in order, the updates of a list of options. -/
def applyTapOpts [GooseExts] (fs : List (GoFunc × (TapOpts → TapOpts))) : TapOpts :=
  fs.foldl (fun o f => f.2 o) TapOpts.default

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]

/-- The `annexHash` slice `s` represents the annex: `nil` without one, a
non-`nil` read-only slice holding `sha_annex` with one. -/
def annexRel (s : GoSlice) : Option (List UInt8) → IProp GF
  | none => iprop(⌜s = slice.nil⌝)
  | some a => iprop(⌜s ≠ slice.nil⌝ ∗ s ↦*□ ofU8 (Script.Sighash.Taproot.shaAnnex a))

/-- The extension fields of the options value `v` represent the extension:
`extFlag = 0` without one; `extFlag = 1`, the leaf hash (read-only), the key
version and the code-separator position with one. -/
def extRel (v : txscript.v2.taprootSigHashOptions) :
    Option Script.Sighash.ScriptPathExtension → IProp GF
  | none => iprop(⌜v.extFlag' = W8 0⌝)
  | some e => iprop(⌜v.extFlag' = W8 1 ∧ v.keyVersion' = e.keyVersion.toBitVec ∧
      v.codeSepPos' = e.codeSeparatorPosition.toBitVec⌝ ∗
      v.tapLeafHash' ↦*□ ofU8 e.tapleafHash.bytes)

instance annexRel_persistent (s : GoSlice) (a : Option (List UInt8)) :
    Persistent (annexRel (GF := GF) s a) := by
  cases a <;> unfold annexRel <;> infer_instance

instance extRel_persistent (v : txscript.v2.taprootSigHashOptions)
    (e : Option Script.Sighash.ScriptPathExtension) : Persistent (extRel (GF := GF) v e) := by
  cases e <;> unfold extRel <;> infer_instance

set_option maxRecDepth 20000 in
/-- Below 256, a hash type's byte is a valid Taproot hash type exactly when the
number is `0`–`3` or `0x81`–`0x83`. -/
theorem isValidHashType_ofNat :
    ∀ n : Nat, n < 256 → Script.Sighash.Taproot.isValidHashType (UInt8.ofNat n) =
      decide (n ∈ [0, 1, 2, 3, 129, 130, 131]) := by
  decide

/-- A hash type other than the seven valid ones is not in their list. -/
theorem notMem_validHashTypes (h : w32) (h3 : ¬h = W32 3) (h2 : ¬h = W32 2)
    (h1 : ¬h = W32 1) (h0 : ¬h = W32 0) (h131 : ¬h = W32 131) (h130 : ¬h = W32 130)
    (h129 : ¬h = W32 129) : h.toNat ∉ [0, 1, 2, 3, 129, 130, 131] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (e | e | e | e | e | e | e)
  · exact h0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact h1 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact h2 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact h3 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact h129 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact h130 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact h131 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))

/-- The extension relation does not read `annexHash`. -/
theorem extRel_set_annexHash (v : txscript.v2.taprootSigHashOptions) (r : GoSlice)
    (e : Option Script.Sighash.ScriptPathExtension) :
    extRel (GF := GF) v e ⊢ extRel (txscript.v2.taprootSigHashOptions.mk v.extFlag' r
      v.tapLeafHash' v.keyVersion' v.codeSepPos') e := by
  cases e <;> exact .rfl

/-- **The options struct at `o` represents `opts`**, owned: the annex hash by
`annexRel`, the extension fields by `extRel`. -/
def ownTapOpts (o : Loc) (opts : TapOpts) : IProp GF :=
  iprop(∃ v : txscript.v2.taprootSigHashOptions, o ↦ v ∗ annexRel v.annexHash' opts.annex ∗
    extRel v opts.ext)

/-- Calling the option closure `f` once on options representing `opts` leaves
them representing `upd opts` and returns. (One call: `calcTaprootSignatureHashRaw`
calls each option once, and the closure's own variables are owned by this
assertion.) -/
def tapOptSpec (f : GoFunc) (upd : TapOpts → TapOpts) : IProp GF :=
  iprop(∀ (o : Loc) (opts : TapOpts) (Φ : val → IProp GF),
    ownTapOpts o opts -∗ ▷ (ownTapOpts o (upd opts) -∗ Φ #()) -∗
    WP (App (Val #f) (Val #o)) {{ Φ }})

/-- `defaultTaprootSighashOptions()` returns a pointer to fresh options
representing no annex and no extension. -/
theorem wpDefaultTaprootSighashOptions
    [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
      txscript.v2.defaultTaprootSighashOptions.impl] :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.defaultTaprootSighashOptions [])) (Val #()))
    {{ (o : Loc), RET #o; ownTapOpts o TapOpts.default }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  unfold ownTapOpts
  iexists _
  iframe
  simp only [TapOpts.default, annexRel, extRel]
  isplit <;> ipureintro <;> rfl

/-- `WithBaseTapscriptVersion(codeSepPos, tapLeafHash)` with a read-only leaf
hash of 32 bytes returns a closure that sets the extension to that leaf hash,
key version 0 and the code-separator position. -/
theorem wpWithBaseTapscriptVersion
    [FuncUnfold txscript.v2.WithBaseTapscriptVersion []
      txscript.v2.WithBaseTapscriptVersion.impl]
    (pos : w32) (sl : GoSlice) (leaf : Hash256) :
    {{ (sl ↦*□ ofU8 leaf.bytes : IProp GF) }}
      (App (App (Val #(functions txscript.v2.WithBaseTapscriptVersion [])) (Val #pos)) (Val #sl))
    {{ (f : GoFunc), RET #f; tapOptSpec f (fun opts => { opts with
        ext := some ⟨leaf, 0, UInt32.ofBitVec pos⟩ }) }} := by
  wp_start as #Hsl
  wp_auto
  iapply HΦ
  unfold tapOptSpec
  iintro %o %opts %Φ' Ho HΦ'
  unfold ownTapOpts
  icases Ho with ⟨%v, Hv, #Ha, #He⟩
  simp only [txscript.v2.tapscriptSighashExtFlag]
  wp_auto
  iapply HΦ'
  iexists _
  iframe
  simp only [extRel]
  isplitr
  · iexact Ha
  isplitr
  · ipureintro
    exact ⟨trivial, rfl, trivial⟩
  iexact Hsl

/-- `chainhash.HashB(b)` returns a fresh, non-`nil` slice holding the SHA-256
of the slice's bytes, and gives the slice back. -/
theorem wpHashB [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions chainhash.v2.HashB [])) (Val #s))
    {{ (r : GoSlice), RET #r; r ↦* ofU8 (Sha256.sha256 (toU8 data)) ∗ ⌜r ≠ slice.nil⌝ ∗
        s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  ihave Hh := slice_array (GF := GF) hash_ptr 32 _ (by simp [Sha256.sha256_length]) $$ hash
  rw [slice_full_array]
  iapply HΦ
  iframe
  ipureintro
  intro h
  have := congrArg (fun x : GoSlice => x.len) h
  simp only [slice.nil] at this
  exact absurd this (by decide)

/-- `WithAnnex(annex)` with a read-only annex returns a closure that sets the
annex. -/
theorem wpWithAnnex [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (sl : GoSlice) (annex : List w8) :
    {{ (sl ↦*□ annex : IProp GF) }}
      (App (Val #(functions txscript.v2.WithAnnex [])) (Val #sl))
    {{ (f : GoFunc), RET #f;
        tapOptSpec f (fun opts => { opts with annex := some (toU8 annex) }) }} := by
  wp_start as #Hsl
  wp_auto
  iapply HΦ
  unfold tapOptSpec
  iintro %o %opts %Φ' Ho HΦ'
  unfold ownTapOpts
  icases Ho with ⟨%v, Hv, #Ha, #He⟩
  wp_auto
  ihave Hbuf := ownBuffer_new b_ptr $$ b
  ihave #Hw := buffer_writeSpec K.bufferWrite b_ptr
  wp_apply (wpWriteVarBytes K ⟨go.GoType.PointerType bytes.Buffer.ty, #b_ptr⟩
    (ownBuffer GF b_ptr) [] (W32 0) sl annex DFrac.discard) $$ [Hbuf] as ⟨Hbuf, -⟩
  · iframe Hw Hbuf; iexact Hsl
  wp_apply (K.bufferBytes b_ptr _) $$ [Hbuf] as %bs ⟨Hbs, -⟩
  · iframe
  wp_apply +noauto (wpHashB C bs _ (DFrac.own 1)) $$ [Hbs] as %r ⟨Hr, %Hrnn, -⟩
  · iframe
  imod ownSlice_persist $$ Hr with #Hr
  wp_auto
  iapply HΦ'
  iexists { v with annexHash' := r }
  simp only [annexRel]
  isplitl [Hv]
  · iexact Hv
  isplitr
  · isplitr
    · ipureintro; exact Hrnn
    rw [List.nil_append, toU8_ofU8, Script.Sighash.Taproot.shaAnnex]
    iexact Hr
  iapply extRel_set_annexHash
  iexact He

/-- For a hash type below 256, `isValidTaprootSigHash(hashType)` returns
`Taproot.isValidHashType` of its byte. -/
theorem wpIsValidTaprootSigHash
    [txscript.v2.SigHashType.TypeAssumptions]
    [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
    (h : w32) (hlt : h.toNat < 256) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.isValidTaprootSigHash [])) (Val #h))
    {{ RET #(Script.Sighash.Taproot.isValidHashType (UInt8.ofNat h.toNat)); True }} := by
  rw [isValidHashType_ofNat _ hlt]
  generalize hv : decide (h.toNat ∈ [0, 1, 2, 3, 129, 130, 131]) = v
  wp_start as -
  simp only [txscript.v2.SigHashNone, txscript.v2.SigHashAll, txscript.v2.SigHashDefault]
  wp_auto
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals first
    | (have hv' : v = true := by rw [← hv]; decide
       subst hv'; iapply HΦ; itrivial)
    | (rename_i H3 H2 H1 H0 H131 H130
       have hv' : v = false := by
         rw [← hv]
         exact decide_eq_false (notMem_validHashTypes h H3 H2 H1 H0 H131 H130 Hif)
       subst hv'; iapply HΦ; itrivial)

/-- The bytes `writeDigestExtensions` appends for an extension: nothing
without one, `ScriptPathExtension.encode` with one. -/
def extBytes : Option Script.Sighash.ScriptPathExtension → List UInt8
  | none => []
  | some e => e.encode

-- `wp_slice_literal` needs the one-element slice literals folded.
attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- On options representing `opts`, any writer and the initialized
`LittleEndian` variable, `o.writeDigestExtensions(w)` appends the extension's
bytes (`extBytes opts.ext`) and returns `nil`. -/
theorem wpWriteDigestExtensions [encoding.binary.ByteOrder.TypeAssumptions]
    (K : SighashContracts GF) (ii : GoInterfaceOk)
    (S : List w8 → IProp GF) (bs : List w8) (o : Loc) (opts : TapOpts)
    (le : encoding.binary.littleEndian) :
    {{ (writeSpec GF ii S ∗ S bs ∗ ownTapOpts o opts ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (Val (o @!! go.GoType.PointerType txscript.v2.taprootSigHashOptions.ty @!!
        go!"writeDigestExtensions")) (Val #(interface.ok ii)))
    {{ RET #interface.nil; S (bs ++ ofU8 (extBytes opts.ext)) ∗ ownTapOpts o opts }} := by
  obtain ⟨an, ex⟩ := opts
  wp_start as ⟨#Hw, HS, Ho, #Hle⟩
  unfold ownTapOpts
  icases Ho with ⟨%v, Hv, #Ha, #He⟩
  simp only [txscript.v2.baseSigHashExtFlag, txscript.v2.tapscriptSighashExtFlag]
  cases ex with
  | none =>
    simp only [extRel, extBytes]
    icases He with %Hf
    wp_auto
    rw [decide_eq_true Hf]
    wp_auto
    iapply HΦ
    rw [show ofU8 [] = ([] : List w8) from rfl, List.append_nil]
    iframe
    isplitr
    · iexact Ha
    ipureintro; exact Hf
  | some e =>
    simp only [extRel, extBytes]
    icases He with ⟨%Hf, #Hleaf⟩
    wp_auto
    have h10 : ¬ v.extFlag' = W8 0 := by rw [Hf.1]; simp
    rw [decide_eq_false h10]
    wp_auto
    rw [decide_eq_true Hf.1]
    wp_auto
    wp_apply (writeSpec_write ii S bs v.tapLeafHash' DFrac.discard _) $$ [HS] as ⟨HS, -⟩
    · iframe Hw HS; iexact Hleaf
    wp_apply wp_slice_literal [v.keyVersion']
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hl, -⟩
    wp_auto
    wp_apply (writeSpec_write _ _ _ _ (DFrac.own 1) _) $$ [HS Hl] as ⟨HS, -⟩
    · iframe Hw HS Hl
    wp_auto
    wp_apply (K.binaryWrite ii S _ le _ _ (BinaryWriteData.uint32 v.codeSepPos')) $$ [HS] as HS
    · iframe Hw HS
    iapply HΦ
    have henc : bs ++ ofU8 e.tapleafHash.bytes ++ [v.keyVersion'] ++
        ofU8 (Codec.encode (UInt32.ofBitVec v.codeSepPos')) = bs ++ ofU8 e.encode := by
      rw [Hf.2.1, Hf.2.2]
      simp [Script.Sighash.ScriptPathExtension.encode, ofU8, List.map_append]
    rw [show ({ toBitVec := v.codeSepPos' } : UInt32) = UInt32.ofBitVec v.codeSepPos' from rfl,
      henc]
    iframe
    isplitr
    · iexact Ha
    isplitr
    · ipureintro; exact Hf
    iexact Hleaf

end
end
end TxscriptSighash
end Perennial
