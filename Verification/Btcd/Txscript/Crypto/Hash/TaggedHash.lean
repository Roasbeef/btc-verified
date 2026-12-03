import Txscript.Crypto.Hash.Sha256
import Txscript.Sighash.Writer

/-!
  # `chainhash.TaggedHash` from its translated body

  `ChainhashTaggedHashContract` (`Contracts.lean`) was assumed: that
  `chainhash.TaggedHash(tag, msgs...)` returns a fresh `chainhash.Hash`
  holding the BIP340 tagged hash of the tag and the concatenated messages.
  The snapshot has the function's body (`TxscriptGoose/Chainhash.lean`):

  ```go
  shaTag, ok := precomputedTags[string(tag)]
  if !ok {
      shaTag = sha256.Sum256(tag)
  }
  h := sha256.New()
  h.Write(shaTag[:])
  h.Write(shaTag[:])
  for _, msg := range msgs {
      h.Write(msg)
  }
  taggedHash := h.Sum(nil)
  hash, _ := NewHash(taggedHash)
  return hash
  ```

  This module proves the contract from that body, Go's generic SHA-256
  (`Sha256.lean`: `wpSum256`, `wpHashNew`, `digestWriteSpec`,
  `digestSumNilContract_of`), the translated bodies of `NewHash` and
  `Hash.SetBytes`, and the tag cache's invariant:

  * `precomputedTagsSha256`, **the tag cache holds SHA-256 hashes**: the
    package variable `precomputedTags` holds, read-only, a map each of whose
    entries is the SHA-256 of its key. Go fills it in the package
    initialiser with `sha256.Sum256` of each BIP340 and BIP341 tag; the
    generated store function chainhash's `spendPathVarsInit` does the same,
    and `TxscriptInit.wpChainhashVarsInit` proves that it leaves this
    invariant. The proof here uses only the invariant, not which tags are
    cached.
  * `NewHashContract`: `chainhash.NewHash` on a 32-byte slice returns a
    pointer to a fresh `Hash` holding those bytes. `newHashContract_of`
    proves it from the bodies of `NewHash` and `SetBytes` (`wpHashSetBytes`).
    `TaggedHash` ignores the error, so the contract says nothing about it.

  Checked claims:
  * `wpHashSetBytes`: `(*Hash).SetBytes` of a 32-byte slice stores the bytes
    and returns a nil error.
  * `newHashContract_of`: `NewHashContract` from the body of `NewHash`.
  * `chainhashTaggedHashContract_of`: `TxscriptCrypto.ChainhashTaggedHashContract`
    from the bodies of `TaggedHash` and `NewHash`, the SHA-256 hypotheses
    and `precomputedTagsSha256`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptHash
namespace S256Go

open crypto.internal.fips140.sha256
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (GF) in
/-- `chainhash.NewHash(s)` of a slice holding 32 bytes `bs` returns a pointer to a fresh
`chainhash.Hash` holding `bs`, with some error value, and gives the slice back. -/
def NewHashContract : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 32 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val #(functions chainhash.v2.NewHash [])) (Val #s))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
        p ↦ (array.mk 32 bs : chainhash.v2.Hash) ∗ s ↦*{dq} bs }}

/-- `(*Hash).SetBytes(s)` on a pointer to a `chainhash.Hash` and a slice holding 32 bytes `bs`
stores `bs` in the hash, returns a nil error and gives the slice back. -/
theorem wpHashSetBytes [chainhash.v2.Hash.TypeAssumptions] (p : Loc) (old : chainhash.v2.Hash)
    (s : GoSlice) (bs : List w8) (dq : DFrac) (hlen : bs.length = 32) :
    {{ (p ↦ old ∗ s ↦*{dq} bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType chainhash.v2.Hash.ty @!! go!"SetBytes")) (Val #s))
    {{ RET #GoInterface.nil; p ↦ (array.mk 32 bs : chainhash.v2.Hash) ∗ s ↦*{dq} bs }} := by
  wp_start as ⟨Hp, Hs⟩
  ihave %Hl := ownSlice_len $$ Hs
  have hs : s.len = W64 32 := by word
  wp_auto
  wp_if_destruct
  · obtain ⟨arr⟩ := old
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
    ihave %Hal := array_len _ _ _ _ $$ Hp
    ihave Hsl := crypto.sha1.slice_of_array_int (V := w8) p 32 (by decide) arr _ (W64 32)
      (by decide) $$ Hp
    rw [TxscriptSighash.slice_full_array]
    wp_apply wp_slice_copy (V := w8) _ arr _ bs dq $$ [Hsl Hs] as %n ⟨-, Hsl, Hs⟩
    · iframe
    have harr : arr.length = bs.length := by omega
    rw [harr, List.take_length, List.drop_of_length_le (le_of_eq harr), List.append_nil]
    ihave Hp := crypto.sha1.array_of_slice_int (V := w8) p 32 (by decide) bs _ (W64 32) Hnn $$ Hsl
    iapply HΦ
    iframe
  · exact absurd hs Hif

/-- Given the translated body of `chainhash.NewHash` and the type facts of `chainhash.Hash`,
`NewHashContract` holds. -/
theorem newHashContract_of [FuncUnfold chainhash.v2.NewHash [] chainhash.v2.NewHash.impl]
    [chainhash.v2.Hash.TypeAssumptions] : NewHashContract GF := by
  intro s bs dq hlen
  wp_start as Hs
  wp_auto
  wp_apply (wpHashSetBytes sh_ptr _ s bs dq hlen) $$ [sh Hs] as ⟨sh, Hs⟩
  · iframe
  iapply HΦ
  iframe

/-- **The tag cache holds SHA-256 hashes.** The package variable `chainhash.precomputedTags`
holds, read-only, a map each of whose entries is the SHA-256 of its key. -/
noncomputable def precomputedTagsSha256 : IProp GF :=
  iprop(∃ (mref : Loc) (m : GMap GoString chainhash.v2.Hash),
    globalAddr chainhash.v2.precomputedTags ↦□ mref ∗ mref ↦$□ m ∗
    ⌜∀ k h, m !! k = some h → h = array.mk 32 (S256.sha256 k)⌝)

/-- `precomputedTagsSha256` is persistent. -/
instance instPersistentPrecomputedTagsSha256 : Persistent (precomputedTagsSha256 (GF := GF)) := by
  unfold precomputedTagsSha256; infer_instance

/-- **`chainhash.TaggedHash` is the BIP340 tagged hash** (`ChainhashTaggedHashContract`): given
the translated bodies of `TaggedHash` and `NewHash`, the type facts of `chainhash.Hash`, that the
generic SHA-256 is the one executed, the FIPS service indicator's specification, `_K`'s
initialisation, the SHA-256 code assumptions and that the tag cache holds SHA-256 hashes,
`TaggedHash(tag, msgs...)` returns a fresh `chainhash.Hash` holding
`SHA-256(SHA-256(tag) ‖ SHA-256(tag) ‖ m₁ ‖ … ‖ mₖ)` and gives every slice back. -/
theorem chainhashTaggedHashContract_of
    [FuncUnfold chainhash.v2.TaggedHash [] chainhash.v2.TaggedHash.impl]
    [FuncUnfold chainhash.v2.NewHash [] chainhash.v2.NewHash.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (K : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (hK : ⊢ sha256K (GF := GF))
    (hT : ⊢ precomputedTagsSha256 (GF := GF)) :
    TxscriptCrypto.ChainhashTaggedHashContract GF := by
  have hN := newHashContract_of (GF := GF)
  have := K.new_unfold; have := K.blockGeneric_unfold; have := K.digest_type
  have := K.hash_type; have := K.bits; have := K.byteorder
  have := E.sum256_unfold; have := E.hashNew_unfold; have := E.block_unfold
  unfold precomputedTagsSha256 at hT
  intro stag smsgs tag slices msgs dqTag dqMsgs dqMsg hlen
  wp_start as ⟨Htag, Hsl, Hms⟩
  ihave #HT := hT
  icases HT with ⟨%mref, %m, #Hg, #Hm, %Hm⟩
  wp_auto
  wp_apply (wp_bytes_to_string stag tag dqTag) $$ [Htag] as Htag
  · iexact Htag
  wp_apply (wp_map_lookup2 (K := GoString) (V := chainhash.v2.Hash) go.string chainhash.v2.Hash.ty
    mref m tag DFrac.discard) $$ [Hm] as -
  · iexact Hm
  ihave #HK := hK
  rcases hk : m !! tag with _ | h
  on_goal 1 =>
    simp only [Option.isSome_none, Bool.false_eq_true, decide_false, Option.getD_none]
    wp_auto
    wp_apply (wpSum256 K E hR stag tag dqTag) $$ [Htag] as Htag
    on_goal 1 => iframe; iexact HK
  on_goal 2 =>
    rw [Hm tag h hk]
    simp only [Option.isSome_some, _root_.decide_true, Option.getD_some]
    wp_auto
  all_goals
    wp_apply (wpHashNew K E) as %p ⟨%v, Hp, %Hv⟩
    ihave #Hw := digestWriteSpec K E hK (interface.mk (go.GoType.PointerType Digest.ty) #p)
    imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ shaTag with #shaTag
    ihave #Hsh := TxscriptSighash.slice_array_dq (GF := GF) shaTag_ptr 32 _ DFrac.discard
      (by simp [S256Go.sha256_go, ofU8, Sha256.sha256_length]) $$ shaTag
    rw [TxscriptSighash.slice_full_array]
    ihave Hd : iprop(sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #p) [])
      $$ [Hp]
    · iexists p, v; iframe; ipureintro; exact ⟨rfl, Hv⟩
    wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
      (interface.mk (go.GoType.PointerType Digest.ty) #p)
      (sha256Digest (interface.mk (go.GoType.PointerType Digest.ty) #p)) [] _ DFrac.discard _)
      $$ [Hd] as ⟨Hd, -⟩
    · iframe; iframe Hw Hsh
    rw [TxscriptSighash.slice_full_array]
    wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
      (interface.mk (go.GoType.PointerType Digest.ty) #p)
      (sha256Digest (interface.mk (go.GoType.PointerType Digest.ty) #p)) _ _ DFrac.discard _)
      $$ [Hd] as ⟨Hd, -⟩
    · iframe; iframe Hw Hsh
    wp_auto
    ihave %Hslen := ownSlice_len $$ Hsl
    simp only [List.nil_append]
    ihave IH : iprop(∃ (n : w64) (vm : GoSlice),
        "i" ∷ i_ptr ↦ n ∗
        "msg" ∷ msg_ptr ↦ vm ∗
        "Hsl" ∷ smsgs ↦*{dqMsgs} slices ∗
        "Hms" ∷ ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) ∗
        "Hd" ∷ sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #p)
          ((array.mk 32 (S256.sha256 tag)).arr ++ (array.mk 32 (S256.sha256 tag)).arr ++
            (msgs.take (sint.Z n).toNat).flatten) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z smsgs.len⌝) $$ [i msg Hsl Hms Hd]
    · iexists _, _
      iframe
      simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, List.take_zero,
        List.flatten_nil, List.append_nil]
      iframe
      ipureintro
      exact ⟨le_refl _, Hslen.2⟩
    wp_for IH
    wp_if_destruct
    · have Hlt : (sint.Z n).toNat < slices.length := by word
      obtain ⟨sn, Hsn⟩ : ∃ sn, slices[(sint.Z n).toNat]? = some sn :=
        ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨dn, Hdn⟩ : ∃ dn, msgs[(sint.Z n).toNat]? = some dn :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have Hbound : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z smsgs.len := ⟨Hn.1, Hif⟩
      simp only [Hbound, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index smsgs (sint.Z n) slices dqMsgs sn Hn.1 $$ [Hsl] with Hsl
      · iframe; ipureintro; exact Hsn
      have Hz : (slices.zip msgs)[(sint.Z n).toNat]? = some (sn, dn) := by
        simp [List.getElem?_zip_eq_some, Hsn, Hdn]
      icases (BigSepL.bigSepL_lookup_acc (Φ := fun _ q => (q.1 ↦*{dqMsg} q.2 : IProp GF)) Hz).1
        $$ Hms with ⟨Hel, Hback⟩
      wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
        (interface.mk (go.GoType.PointerType Digest.ty) #p)
        (sha256Digest (interface.mk (go.GoType.PointerType Digest.ty) #p)) _ sn dqMsg dn)
        $$ [Hd Hel] as ⟨Hd, Hel⟩
      · iframe; iframe Hw
      wp_for_post
      have hset : (slices.zip msgs).set (sint.Z n).toNat (sn, dn) = slices.zip msgs := by
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp Hz
        rw [← heq]; exact List.set_getElem_self hlt
      ihave Hms := Hback $$ %((sn, dn)) Hel
      rw [hset]
      have hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by word
      have htake : (msgs.take ((sint.Z n).toNat + 1)).flatten =
          (msgs.take (sint.Z n).toNat).flatten ++ dn := by
        rw [List.take_add_one, Hdn]; simp
      iframe
      iexists (n + W64 1), sn
      iframe
      rw [hn1, htake]
      simp only [List.append_assoc]
      iframe
      ipureintro
      word
    · have hend : (sint.Z n).toNat = msgs.length := by word
      rw [hend, List.take_of_length_le (le_refl _)]
      wp_apply (digestSumNilContract_of K E hR hK
        (interface.mk (go.GoType.PointerType Digest.ty) #p) _) $$ [Hd] as %r ⟨Hr, Hd⟩
      · iexact Hd
      have heq : Sha256.sha256 (toU8 (S256.sha256 tag ++ S256.sha256 tag ++ msgs.flatten)) =
          Btcd.ScriptCrypto.taggedHashBytes (toU8 tag) (toU8 msgs.flatten) := by
        rw [TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_append, sha256_go,
          TxscriptCrypto.toU8_ofU8]
        rfl
      rw [heq]
      wp_apply (hN r (ofU8 (Btcd.ScriptCrypto.taggedHashBytes (toU8 tag) (toU8 msgs.flatten)))
        (DFrac.own 1) (by simp [Btcd.ScriptCrypto.taggedHashBytes, Sha256.sha256_length])) $$ [Hr]
        as %q %err ⟨Hq, Hr⟩
      · iexact Hr
      iapply HΦ
      iframe

end

end S256Go
end TxscriptHash
end Perennial
