import Txscript.Crypto.Hash.TaggedHash

/-!
  # The package initialisation of SHA-256's `_K` and chainhash's tag cache

  `generate_sha256.py` adds `spendPathVarsInit` to Go's
  `crypto/internal/fips140/sha256` (through a Goose overlay): the store
  `_K = [...]uint32{...}` with the initialiser expression of the round-constant
  table copied verbatim, and `spendPathAlloc`, the allocation step of `_K`
  copied from Goose's `initialize'`. `generate_txscript.py` does the same for
  chainhash: its `spendPathVarsInit` stores the seven tags and then the tag
  cache `precomputedTags`, whose map literal hashes each tag with
  `sha256.Sum256`, as `hash.go`'s `var` block does.

  The proofs here run those translated functions. The `_K` store gives the
  literal's 64 words, which are `S256.goK` by evaluation (and BtcLean's FIPS
  180-4 constants by `sha256K_eq_roundConstants`). The tag cache is built by
  seven calls of `Sum256`, each proved by `wpSum256` from Go's generic
  SHA-256 with `_K` already stored, so every entry is the Go-shaped SHA-256 of
  its key; no digest is evaluated.

  Checked claims:
  * `wpSha256Alloc`, `wpSha256VarsInit`: the allocation leaves `_K` zero, and
    the store leaves it holding `S256.goK`.
  * `tagCache_insert`: adding a key with its SHA-256 to a map whose entries
    are the SHA-256 of their keys keeps that property.
  * `wpChainhashVarsInit`: from zero-valued variables and `sha256K`,
    chainhash's `spendPathVarsInit()` leaves the three BIP341 tags holding
    their strings and `precomputedTags` holding a map each of whose entries
    is the SHA-256 of its key.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptInit

open TxscriptHash.S256Go

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- SHA-256's `spendPathAlloc` allocates `_K`, zero-valued. -/
theorem wpSha256Alloc :
    {{ (True : IProp GF) }} (App (Val crypto.internal.fips140.sha256.spendPathAlloc) (Val #()))
    {{ RET #(); globalAddr crypto.internal.fips140.sha256._K ↦ (zero_val (GoArray w32 64)) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := GoArray w32 64) _ _) as H
  iapply HΦ $$ H

/-- SHA-256's `spendPathVarsInit()` stores the round-constant literal, `S256.goK`, in `_K`. -/
theorem wpSha256VarsInit [FuncUnfold crypto.internal.fips140.sha256.spendPathVarsInit []
      crypto.internal.fips140.sha256.spendPathVarsInit.impl] :
    {{ (globalAddr crypto.internal.fips140.sha256._K ↦ (zero_val (GoArray w32 64)) : IProp GF) }}
      (App (Val #(functions crypto.internal.fips140.sha256.spendPathVarsInit [])) (Val #()))
    {{ RET #(); globalAddr crypto.internal.fips140.sha256._K ↦
        (array.mk 64 TxscriptHash.S256.goK : GoArray w32 64) }} := by
  wp_start as H
  wp_auto
  iapply HΦ
  iExactEq H
  rfl

end

/-- Adding a key `k` with the value `f k` to a map each of whose entries is `f` of its key keeps
every entry `f` of its key. -/
theorem tagCache_insert {K V : Type} [DecidableEq K] (f : K → V) (m : GMap K V) (k : K)
    (hm : ∀ k' h, m !! k' = some h → h = f k') :
    ∀ k' h, (<[k := f k]> m) !! k' = some h → h = f k' := by
  intro k' h hk
  rw [GMap.lookup_insert_eq_iff] at hk
  split at hk
  · subst_vars; cases hk; rfl
  · exact hm k' h hk

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [chainhash.v2.Hash.TypeAssumptions]

/-- With `_K` initialised and Go's generic SHA-256 (the hypotheses of `wpSum256`), chainhash's
`spendPathVarsInit()`, run on its eight zero-valued package variables, leaves the three BIP341
tags `TagTapSighash`, `TagTapLeaf` and `TagTapBranch` holding read-only slices of their strings,
and `precomputedTags` holding a map each of whose entries is the Go-shaped SHA-256 of its key. -/
theorem wpChainhashVarsInit
    [FuncUnfold chainhash.v2.spendPathVarsInit [] chainhash.v2.spendPathVarsInit.impl]
    (K : Sha256Code) (E : GenericSha256Executed) (hR : RecordApprovedSpec (GF := GF) (hG := hG)) :
    {{ (sha256K ∗
        globalAddr chainhash.v2.TagBIP0340Challenge ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagBIP0340Aux ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagBIP0340Nonce ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapSighash ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapLeaf ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapBranch ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.TagTapTweak ↦ (zero_val GoSlice) ∗
        globalAddr chainhash.v2.precomputedTags ↦ (zero_val GoMap) : IProp GF) }}
      (App (Val #(functions chainhash.v2.spendPathVarsInit [])) (Val #()))
    {{ (sS sL sB : GoSlice) (mref : Loc) (m : GMap GoString chainhash.v2.Hash), RET #();
        globalAddr chainhash.v2.TagTapSighash ↦ sS ∗ sS ↦*□ go!"TapSighash" ∗
        globalAddr chainhash.v2.TagTapLeaf ↦ sL ∗ sL ↦*□ go!"TapLeaf" ∗
        globalAddr chainhash.v2.TagTapBranch ↦ sB ∗ sB ↦*□ go!"TapBranch" ∗
        globalAddr chainhash.v2.precomputedTags ↦ mref ∗ mref ↦$ m ∗
        ⌜∀ k h, m !! k = some h → h = array.mk 32 (TxscriptHash.S256.sha256 k)⌝ }} := by
  have := K.new_unfold; have := K.blockGeneric_unfold; have := K.digest_type
  have := K.hash_type; have := K.bits; have := K.byteorder
  have := E.sum256_unfold; have := E.hashNew_unfold; have := E.block_unfold
  wp_start as ⟨#HK, H1, H2, H3, H4, H5, H6, H7, Hm⟩
  wp_apply (wp_string_to_bytes _) as %s1 ⟨Hs1, -⟩
  wp_apply (wp_string_to_bytes _) as %s2 ⟨Hs2, -⟩
  wp_apply (wp_string_to_bytes _) as %s3 ⟨Hs3, -⟩
  wp_apply (wp_string_to_bytes _) as %sS ⟨HsS, -⟩
  wp_apply (wp_string_to_bytes _) as %sL ⟨HsL, -⟩
  wp_apply (wp_string_to_bytes _) as %sB ⟨HsB, -⟩
  wp_apply (wp_string_to_bytes _) as %s7 ⟨Hs7, -⟩
  imod ownSlice_persist $$ Hs1 with #Hs1
  imod ownSlice_persist $$ Hs2 with #Hs2
  imod ownSlice_persist $$ Hs3 with #Hs3
  imod ownSlice_persist $$ HsS with #HsS
  imod ownSlice_persist $$ HsL with #HsL
  imod ownSlice_persist $$ HsB with #HsB
  imod ownSlice_persist $$ Hs7 with #Hs7
  wp_apply (wp_bytes_to_string s1 _ DFrac.discard) $$ [] as -
  · iexact Hs1
  wp_apply (wpSum256 K E hR s1 _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact Hs1
  wp_apply (wp_bytes_to_string s2 _ DFrac.discard) $$ [] as -
  · iexact Hs2
  wp_apply (wpSum256 K E hR s2 _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact Hs2
  wp_apply (wp_bytes_to_string s3 _ DFrac.discard) $$ [] as -
  · iexact Hs3
  wp_apply (wpSum256 K E hR s3 _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact Hs3
  wp_apply (wp_bytes_to_string sS _ DFrac.discard) $$ [] as -
  · iexact HsS
  wp_apply (wpSum256 K E hR sS _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact HsS
  wp_apply (wp_bytes_to_string sL _ DFrac.discard) $$ [] as -
  · iexact HsL
  wp_apply (wpSum256 K E hR sL _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact HsL
  wp_apply (wp_bytes_to_string sB _ DFrac.discard) $$ [] as -
  · iexact HsB
  wp_apply (wpSum256 K E hR sB _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact HsB
  wp_apply (wp_bytes_to_string s7 _ DFrac.discard) $$ [] as -
  · iexact Hs7
  wp_apply (wpSum256 K E hR s7 _ DFrac.discard) $$ [] as -
  · isplitr
    · iexact HK
    iexact Hs7
  wp_apply (wp_map_make1 (K := GoString) (V := chainhash.v2.Hash) go.string chainhash.v2.Hash.ty)
    as %mref Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  wp_apply (wp_mapInsert go.string mref _ _ _) $$ [Hmap] as Hmap
  · iexact Hmap
  iapply HΦ
  iframe
  isplitr
  · iexact HsS
  isplitr
  · iexact HsL
  isplitr
  · iexact HsB
  ipureintro
  let f : GoString → chainhash.v2.Hash := fun k => array.mk 32 (TxscriptHash.S256.sha256 k)
  refine tagCache_insert f _ _ (tagCache_insert f _ _ (tagCache_insert f _ _
    (tagCache_insert f _ _ (tagCache_insert f _ _ (tagCache_insert f _ _
      (tagCache_insert f _ _ ?_))))))
  intro k h hk
  simp at hk

end

end TxscriptInit
end Perennial
