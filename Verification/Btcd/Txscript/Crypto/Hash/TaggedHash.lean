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
  `digestSumNilContract_of`) and two facts the snapshot cannot supply:

  * `precomputedTagsSha256`, **the tag cache holds SHA-256 hashes**: the
    package variable `precomputedTags` holds, read-only, a map each of whose
    entries is the SHA-256 of its key. Go fills it in the package
    initialiser with `sha256.Sum256` of each BIP340 and BIP341 tag;
    chainhash's `initialize'` is not in the snapshot (it needs
    `encoding/json`, `TxscriptGoose/Dropped.txt`), so the map's contents are
    package state, like the other package variables. The proof uses only
    that every entry is the hash of its key, so it holds for any set of
    cached tags, the empty map included.
  * `NewHashContract`: `chainhash.NewHash` on a 32-byte slice returns a
    pointer to a fresh `Hash` holding those bytes. Its body (and that of the
    `SetBytes` method it calls) is not in the snapshot, whose generator keeps
    the bodies of chainhash's hash functions only. `TaggedHash` ignores the
    error, so the contract says nothing about it.

  Checked claims:
  * `chainhashTaggedHashContract_of`: `TxscriptCrypto.ChainhashTaggedHashContract`
    from the body of `TaggedHash`, the SHA-256 hypotheses,
    `NewHashContract` and `precomputedTagsSha256`.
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

/-- **The tag cache holds SHA-256 hashes.** The package variable `chainhash.precomputedTags`
holds, read-only, a map each of whose entries is the SHA-256 of its key. -/
noncomputable def precomputedTagsSha256 : IProp GF :=
  iprop(∃ (mref : Loc) (m : GMap GoString chainhash.v2.Hash),
    globalAddr chainhash.v2.precomputedTags ↦□ mref ∗ mref ↦$□ m ∗
    ⌜∀ k h, m !! k = some h → h = array.mk 32 (S256.sha256 k)⌝)

/-- **`chainhash.TaggedHash` is the BIP340 tagged hash** (`ChainhashTaggedHashContract`): given
the translated body of `TaggedHash`, the type facts of `chainhash.Hash`, that the generic SHA-256
is the one executed, the FIPS service indicator's specification, `_K`'s initialisation, the
SHA-256 code assumptions, `NewHashContract` and that the tag cache holds SHA-256 hashes,
`TaggedHash(tag, msgs...)` returns a fresh `chainhash.Hash` holding
`SHA-256(SHA-256(tag) ‖ SHA-256(tag) ‖ m₁ ‖ … ‖ mₖ)` and gives every slice back. -/
theorem chainhashTaggedHashContract_of
    [FuncUnfold chainhash.v2.TaggedHash [] chainhash.v2.TaggedHash.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (K : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (hK : ⊢ sha256K (GF := GF))
    (hN : NewHashContract GF) (hT : ⊢ precomputedTagsSha256 (GF := GF)) :
    TxscriptCrypto.ChainhashTaggedHashContract GF := by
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
