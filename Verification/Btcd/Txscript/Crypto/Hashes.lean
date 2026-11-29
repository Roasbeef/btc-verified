import Txscript.Crypto.Contracts

/-!
  # The scriptcrypto hash wrappers compute the Lean hashes

  Scratch.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcVerified _root_.BtcVerified.Secp256k1 _root_.BtcVerified.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

theorem wpSha256 [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Sha256 [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256 (toU8 data))) : GoArray w8 32); s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

theorem wpSha1 [FuncUnfold scriptcrypto.Sha1 [] scriptcrypto.Sha1.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Sha1 [])) (Val #s))
    {{ RET #(array.mk 20 (ofU8 (Sha1.sha1 (toU8 data))) : GoArray w8 20); s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sha1Sum s data dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

theorem wpHash256 [FuncUnfold scriptcrypto.Hash256 [] scriptcrypto.Hash256.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Hash256 [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256d (toU8 data))) : GoArray w8 32); s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.doubleHashH s data dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

theorem wpHash160 [FuncUnfold scriptcrypto.Hash160 [] scriptcrypto.Hash160.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Hash160 [])) (Val #s))
    {{ RET #(array.mk 20 (ofU8 (Hash160.hash160 (toU8 data))) : GoArray w8 20); s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  ihave Hsl := slice_array (GF := GF) h_ptr _ _ (by simp [Sha256.sha256_length]) $$ h
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) h_ptr) (W64 32 - W64 0) (W64 32 - W64 0) =
      slice.mk h_ptr (W64 32) (W64 32) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (C.ripemd160 (slice.mk h_ptr (W64 32) (W64 32)) _ (DFrac.own 1)) $$ [Hsl] as Hsl
  · iexact Hsl
  rw [toU8_ofU8, show Ripemd160.ripemd160 (Sha256.sha256 (toU8 data)) = Hash160.hash160 (toU8 data) from rfl]
  iapply HΦ $$ Hs

-- `wp_slice_literal` needs the one-element slice literal folded.
attribute [-instance] go.SliceSemantics.composite_literal_slice in
theorem wpTaggedHash [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (stag smsg : GoSlice) (tag msg : List w8)
    (dqTag dqMsg : DFrac) :
    {{ (stag ↦*{dqTag} tag ∗ smsg ↦*{dqMsg} msg : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TaggedHash [])) (Val #stag)) (Val #smsg))
    {{ RET #(array.mk 32 (ofU8 (taggedHashBytes (toU8 tag) (toU8 msg))) : GoArray w8 32);
        stag ↦*{dqTag} tag ∗ smsg ↦*{dqMsg} msg }} := by
  wp_start as ⟨Htag, Hmsg⟩
  wp_auto
  wp_apply wp_slice_literal [smsg]
  isplitr
  · ipureintro; rfl
  iintro %single ⟨Hsingle, -⟩
  wp_auto
  wp_apply (C.chainhashTaggedHash stag _ tag [smsg] [msg] dqTag (DFrac.own 1) dqMsg rfl)
    $$ [Htag Hsingle Hmsg] as %p ⟨Hp, Htag, Hsingle, Hmsg⟩
  · simp only [List.zip_cons_cons, List.zip_nil_right]
    iframe
    iapply BigSepL.bigSepL_nil.2
    itrivial
  icases Hmsg with ⟨Hmsg, -⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  iapply HΦ
  iframe

theorem wpTapTweakHash [FuncUnfold scriptcrypto.TapTweakHash [] scriptcrypto.TapTweakHash.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (sik smr stag : GoSlice) (internalKey merkleRoot : List w8)
    (dq : DFrac) (small : internalKey.length + merkleRoot.length < 2 ^ 63) :
    {{ (sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        globalAddr chainhash.v2.TagTapTweak ↦□ stag ∗ stag ↦*□ ofU8 tapTweakTag : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TapTweakHash [])) (Val #sik)) (Val #smr))
    {{ RET #(array.mk 32 (ofU8 (Script.Taproot.tapTweak (toU8 internalKey) (toU8 merkleRoot))) :
          GoArray w8 32);
        sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot }} := by
  wp_start as ⟨Hik, Hmr, #Hglobal, #Htag⟩
  ihave %Hlik := ownSlice_len $$ Hik
  ihave %Hlmr := ownSlice_len $$ Hmr
  wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (sik.len + smr.len) (by word)) as %sl ⟨Hsl, Hcap, -⟩
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ sik internalKey dq)
    $$ [Hsl Hcap Hik] as %sl1 ⟨Hsl1, Hcap1, Hik⟩
  · iframe
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl1 _ smr merkleRoot dq)
    $$ [Hsl1 Hcap1 Hmr] as %sl2 ⟨Hsl2, Hcap2, Hmr⟩
  · iframe
  wp_auto
  wp_apply (wpTaggedHash C stag sl2 _ _ DFrac.discard (DFrac.own 1)) $$ [Htag Hsl2] as ⟨-, -⟩
  · iframe; iexact Htag
  rw [List.replicate_zero, List.nil_append, toU8_ofU8, toU8_append,
    ← tapTweak_eq_taggedHashBytes]
  iapply HΦ
  iframe

end
end TxscriptCrypto
end Perennial
