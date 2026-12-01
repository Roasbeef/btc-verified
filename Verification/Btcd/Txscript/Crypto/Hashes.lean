import Txscript.Crypto.Contracts
import Txscript.Crypto.Hash.Sha1
import Txscript.Crypto.Hash.Ripemd160

/-!
  # The scriptcrypto hash wrappers compute the Lean hashes

  Six of the eleven `scriptcrypto` bodies the snapshot keeps are hash
  wrappers, and `chainhash.DoubleHashH` is the body one of them calls. Each
  triple follows the translated body to the calls it makes and uses the
  callee's contract from `Contracts.lean`; nothing else is assumed.

  * `Sha256`, `Sha1`: one call each to `crypto/sha256.Sum256` and
    `crypto/sha1.Sum` (`Sum256Contract`, and `Sha1SumContract`, which
    `Hash/Sha1.lean` proves: `C.sha1Sum`).
  * `chainhash.DoubleHashH`: `Sum256`, then `Sum256` on the slice `first[:]`
    of the local digest array, returned as a `chainhash.Hash`. Its body is in
    the snapshot since commit c15308e, so it is proved, not assumed.
  * `Hash256`: one call to `chainhash.DoubleHashH` (`wpDoubleHashH`).
  * `Hash160`: `Sum256`, then `Ripemd160` (proved in `Hash/Ripemd160.lean`:
    `C.ripemd160`) on the slice
    `h[:]` of the local digest array. The proof turns the array's
    points-to into the slice's (`slice_array`), so `Ripemd160` reads exactly
    the 32 digest bytes.
  * `TaggedHash`: packs `msg` into the one-element variadic slice
    `[][]byte{msg}` and calls `chainhash.TaggedHash`
    (`ChainhashTaggedHashContract`), then copies the result out of the
    returned pointer. The Lean `Secp256k1.taggedHash` takes a `String` tag;
    the Go takes bytes. `taggedHashBytes` is the byte form, and
    `taggedHash_eq_taggedHashBytes` (definitional) relates them on the tag's
    UTF-8 bytes (`wpTaggedHash_string`).
  * `TapTweakHash`: `make([]byte, 0, len(k)+len(m))`, two `append`s, and
    `TaggedHash(chainhash.TagTapTweak, msg)`. It reads the package variable
    `TagTapTweak`, so the triple requires that variable initialized with the
    bytes of `"TapTweak"` (read-only), as the package initializer leaves it;
    and the two lengths summing below `2 ^ 63`, so Go's `int` sum does not
    wrap and `make` does not panic.

  Checked claims:
  * `wpSha256`, `wpSha1`, `wpDoubleHashH`, `wpHash256`, `wpHash160`: each
    returns the Lean digest (`Sha256.sha256`, `Sha1.sha1`, `Sha256.sha256d`
    twice, `Hash160.hash160`) of the input bytes and gives the slice back.
  * `wpTaggedHash`, `wpTaggedHash_string`: `TaggedHash` returns
    `taggedHashBytes tag msg`, which for a tag slice holding a `String`'s
    UTF-8 bytes is `Secp256k1.taggedHash`.
  * `wpTapTweakHash`: `TapTweakHash` returns `Taproot.tapTweak` of the
    internal key and the merkle root.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptCrypto

open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Btcd.ScriptCrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Given read access to a slice holding `data`, the translated `Sha256`
returns the SHA-256 digest of its bytes as a `[32]byte` value and gives the
slice back. -/
theorem wpSha256 [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Sha256 [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256 (toU8 data))) : GoArray w8 32);
        s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

/-- Given read access to a slice holding `data`, the translated `Sha1`
returns the SHA-1 digest of its bytes as a `[20]byte` value and gives the
slice back. -/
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

/-- Given read access to a slice holding `data`, the translated
`chainhash.DoubleHashH` returns `sha256d` of its bytes as a `chainhash.Hash`
value and gives the slice back. -/
theorem wpDoubleHashH [FuncUnfold chainhash.v2.DoubleHashH [] chainhash.v2.DoubleHashH.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions chainhash.v2.DoubleHashH [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256d (toU8 data))) : chainhash.v2.Hash);
        s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  -- `first[:]` is a slice over the local array holding the first digest.
  ihave Hsl := slice_array (GF := GF) first_ptr _ _ (by simp [Sha256.sha256_length]) $$ first
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) first_ptr) (W64 32 - W64 0)
      (W64 32 - W64 0) = slice.mk first_ptr (W64 32) (W64 32) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (C.sum256 (slice.mk first_ptr (W64 32) (W64 32)) _ (DFrac.own 1)) $$ [Hsl] as Hsl
  · iexact Hsl
  dsimp only
  rw [toU8_ofU8, show Sha256.sha256 (Sha256.sha256 (toU8 data)) = Sha256.sha256d (toU8 data)
    from rfl]
  iapply HΦ $$ Hs

/-- Given read access to a slice holding `data`, the translated `Hash256`
returns `sha256d` of its bytes as a `[32]byte` value and gives the slice
back. -/
theorem wpHash256 [FuncUnfold scriptcrypto.Hash256 [] scriptcrypto.Hash256.impl]
    [FuncUnfold chainhash.v2.DoubleHashH [] chainhash.v2.DoubleHashH.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Hash256 [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256d (toU8 data))) : GoArray w8 32);
        s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (wpDoubleHashH C s data dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

/-- Given read access to a slice holding `data`, the translated `Hash160`
returns `hash160` (RIPEMD-160 of SHA-256) of its bytes as a `[20]byte` value
and gives the slice back. -/
theorem wpHash160 [FuncUnfold scriptcrypto.Hash160 [] scriptcrypto.Hash160.impl]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions scriptcrypto.Hash160 [])) (Val #s))
    {{ RET #(array.mk 20 (ofU8 (Hash160.hash160 (toU8 data))) : GoArray w8 20);
        s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  -- `h[:]` is a slice over the local array holding the SHA-256 digest.
  ihave Hsl := slice_array (GF := GF) h_ptr _ _ (by simp [Sha256.sha256_length]) $$ h
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) h_ptr) (W64 32 - W64 0) (W64 32 - W64 0) =
      slice.mk h_ptr (W64 32) (W64 32) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (C.ripemd160 (slice.mk h_ptr (W64 32) (W64 32)) _ (DFrac.own 1)) $$ [Hsl] as Hsl
  · iexact Hsl
  rw [toU8_ofU8,
    show Ripemd160.ripemd160 (Sha256.sha256 (toU8 data)) = Hash160.hash160 (toU8 data) from rfl]
  iapply HΦ $$ Hs

-- `wp_slice_literal` needs the one-element slice literal folded.
attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- Given read access to a tag slice and a message slice, the translated
`TaggedHash` returns the BIP340 tagged hash `taggedHashBytes` of their bytes
as a `[32]byte` value and gives both slices back. -/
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

/-- Given read access to an internal-key slice and a merkle-root slice whose
lengths sum below `2 ^ 63`, and the initialized package variable
`chainhash.TagTapTweak` holding the bytes of `"TapTweak"`, the translated
`TapTweakHash` returns BIP341's `tapTweak` of the two byte strings as a
`[32]byte` value and gives both slices back. -/
theorem wpTapTweakHash
    [FuncUnfold scriptcrypto.TapTweakHash [] scriptcrypto.TapTweakHash.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (sik smr stag : GoSlice) (internalKey merkleRoot : List w8)
    (dq : DFrac) (small : internalKey.length + merkleRoot.length < 2 ^ 63) :
    {{ (sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot ∗
        globalAddr chainhash.v2.TagTapTweak ↦□ stag ∗
        stag ↦*□ ofU8 tapTweakTag : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TapTweakHash [])) (Val #sik)) (Val #smr))
    {{ RET #(array.mk 32 (ofU8 (Script.Taproot.tapTweak (toU8 internalKey) (toU8 merkleRoot))) :
          GoArray w8 32);
        sik ↦*{dq} internalKey ∗ smr ↦*{dq} merkleRoot }} := by
  wp_start as ⟨Hik, Hmr, #Hglobal, #Htag⟩
  ihave %Hlik := ownSlice_len $$ Hik
  ihave %Hlmr := ownSlice_len $$ Hmr
  wp_auto
  -- `make([]byte, 0, len(internalKey)+len(merkleRoot))`: the sum does not overflow.
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (sik.len + smr.len) (by word))
    as %sl ⟨Hsl, Hcap, -⟩
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ sik internalKey dq)
    $$ [Hsl Hcap Hik] as %sl1 ⟨Hsl1, Hcap1, Hik⟩
  · iframe
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl1 _ smr merkleRoot dq)
    $$ [Hsl1 Hcap1 Hmr] as %sl2 ⟨Hsl2, Hcap2, Hmr⟩
  · iframe
  wp_auto
  wp_apply (wpTaggedHash C stag sl2 _ _ DFrac.discard (DFrac.own 1)) $$ [Htag Hsl2]
    as ⟨-, -⟩
  · iframe; iexact Htag
  rw [List.replicate_zero, List.nil_append, toU8_ofU8, toU8_append,
    ← tapTweak_eq_taggedHashBytes]
  iapply HΦ
  iframe

/-- With the tag slice holding the UTF-8 bytes of a `String` tag, the
translated `TaggedHash` returns the Lean rule's `Secp256k1.taggedHash` of
that tag and the message bytes. -/
theorem wpTaggedHash_string [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (stag smsg : GoSlice) (tag : String) (msg : List w8)
    (dqTag dqMsg : DFrac) :
    {{ (stag ↦*{dqTag} ofU8 tag.toUTF8.toList ∗ smsg ↦*{dqMsg} msg : IProp GF) }}
      (App (App (Val #(functions scriptcrypto.TaggedHash [])) (Val #stag)) (Val #smsg))
    {{ RET #(array.mk 32 (ofU8 (taggedHash tag (toU8 msg))) : GoArray w8 32);
        stag ↦*{dqTag} ofU8 tag.toUTF8.toList ∗ smsg ↦*{dqMsg} msg }} := by
  have h := wpTaggedHash C stag smsg (ofU8 tag.toUTF8.toList) msg dqTag dqMsg
  rwa [toU8_ofU8, ← taggedHash_eq_taggedHashBytes] at h

end
end TxscriptCrypto
end Perennial
