import BtcLean.Crypto.Collision
import BtcLean.Script.Ext.Key

/-!
  # Binding of layertree's CCV commitment

  `ccvSpk r m` commits a tree output to its state root `r` and script tree
  `m` (`Ext.Key`). Injectivity of a concrete 32-byte hash is false by
  pigeonhole, so binding is stated as collision extraction, in the style of
  `BtcLean/Crypto/Collision.lean`: two pairs `(r, m)`, `(r', m')` with the
  same scriptPubKey are equal, or one of the following is exhibited at the
  hash applications the two computations made:

  * a SHA-256 collision between the data-tweak inputs `NUMS ‖ r` and
    `NUMS ‖ r'`;
  * a `TapTweak` collision between `ik ‖ m` and `ik ‖ m'`, where `ik` is the
    (common) internal key;
  * a collision of the two-scalar key map
    `ccvKeyMap s t = x(lift_x(x(NUMS + s⋅G)) + t⋅G)` at the two computations'
    scalars (`KeyMapCollision`).

  The last disjunct is the elliptic-curve part. Two distinct scalar pairs
  with the same key give either a discrete-logarithm relation for the NUMS
  point or a linear relation modulo the group order between the hash
  outputs; deriving that relation needs the group law of secp256k1, which
  `BtcLean/Crypto/Secp256k1` does not provide, so it is left as the named
  predicate `KeyMapCollision`. A consumer that assumes it does not occur at
  the two computations (`ccvSpk_injective_of`) gets equality outright; no
  such assumption is an axiom.

  Checked claims:
  * `bytesOfNat_natOfBytes`, `natOfBytes_injective`: reading bytes as a
    number loses nothing among strings of one length.
  * `ccvSpk_eq_extract`: equal `ccvSpk` scriptPubKeys give equal `(r, m)`,
    or a SHA-256 collision, or a `TapTweak` collision, or a key-map
    collision, at the two computations' inputs.
  * `ccvSpk_injective_of`: with none of those collisions at those inputs,
    equal scriptPubKeys give equal `(r, m)`.
-/

namespace BtcLean.Script.Ext

open BtcLean.Secp256k1 BtcLean.Script.Taproot

/-- Encoding a byte string's number in as many bytes as it has gives the
string back. -/
theorem bytesOfNat_natOfBytes (bytes : List UInt8) :
    bytesOfNat bytes.length (natOfBytes bytes) = bytes := by
  induction bytes using List.reverseRecOn with
  | nil => rfl
  | append_singleton init b ih =>
    rw [List.length_append, List.length_singleton, bytesOfNat, natOfBytes_append_singleton]
    have hb := b.toNat_lt
    have h1 : (natOfBytes init * 256 + b.toNat) / 256 = natOfBytes init := by omega
    have h2 : (natOfBytes init * 256 + b.toNat) % 256 = b.toNat := by omega
    rw [h1, h2, ih, UInt8.ofNat_toNat]

/-- Two byte strings of the same length with the same number are equal. -/
theorem natOfBytes_injective {a b : List UInt8} (hlen : a.length = b.length)
    (h : natOfBytes a = natOfBytes b) : a = b := by
  rw [← bytesOfNat_natOfBytes a, ← bytesOfNat_natOfBytes b, hlen, h]

/-- The two-scalar key map behind `ccvSpk`: the x-only key of
`lift_x(x(NUMS + s⋅G)) + t⋅G`, or `none` where a step fails. -/
def ccvKeyMap (s t : Nat) : Option (List UInt8) :=
  (embedScalar numsKey s).bind fun ik => (tapScalar ik t).map Prod.snd

/-- A collision of the key map: two distinct scalar pairs with the same
defined key. -/
def KeyMapCollision (s t s' t' : Nat) : Prop :=
  (s, t) ≠ (s', t') ∧ ∃ k, ccvKeyMap s t = some k ∧ ccvKeyMap s' t' = some k

/-- The internal key layertree's CCV tier derives from a state root:
`x(NUMS + sha256(NUMS ‖ r)⋅G)`. -/
def ccvInternalKey (r : List UInt8) : Option (List UInt8) :=
  embedScalar numsKey (dataTweakScalar numsKey r)

private theorem ccvSpk_eq_some {r m spk : List UInt8} (hr : r ≠ []) (hm : m.length = 32)
    (h : ccvSpk r m = some spk) :
    ∃ ik k, ccvInternalKey r = some ik ∧
      ccvKeyMap (dataTweakScalar numsKey r) (natOfBytes (tapTweak ik m)) = some k ∧
      spk = p2trScript k := by
  have hm0 : m ≠ [] := by rintro rfl; simp at hm
  unfold ccvSpk ccvKey tweakEmbedData at h
  simp only [hr, ↓reduceIte] at h
  cases hik : embedScalar numsKey (dataTweakScalar numsKey r) with
  | none => simp [hik] at h
  | some ik =>
    simp only [hik, hm0, ↓reduceIte, hm, tweakPubKey_eq_tapScalar] at h
    cases htw : tapScalar ik (natOfBytes (tapTweak ik m)) with
    | none => simp [htw] at h
    | some p =>
      simp only [htw, Option.map_some, Option.some.injEq] at h
      refine ⟨ik, p.2, hik, ?_, h.symm⟩
      simp [ccvKeyMap, hik, htw]

/-- Two state roots and script trees (non-empty roots, 32-byte trees) with
the same `ccvSpk` scriptPubKey are equal, or the two computations exhibit a
SHA-256 collision on `NUMS ‖ r` and `NUMS ‖ r'`, a `TapTweak` collision on
`ik ‖ m` and `ik ‖ m'`, or a key-map collision at their scalars. -/
theorem ccvSpk_eq_extract {r r' m m' spk : List UInt8} (hr : r ≠ []) (hr' : r' ≠ [])
    (hm : m.length = 32) (hm' : m'.length = 32) (h : ccvSpk r m = some spk)
    (h' : ccvSpk r' m' = some spk) :
    (r = r' ∧ m = m') ∨ Collision Sha256.sha256 (numsKey ++ r) (numsKey ++ r') ∨
      (∃ ik, ccvInternalKey r = some ik ∧
        Collision (taggedHash "TapTweak") (ik ++ m) (ik ++ m')) ∨
      ∃ ik ik', ccvInternalKey r = some ik ∧ ccvInternalKey r' = some ik' ∧
        KeyMapCollision (dataTweakScalar numsKey r) (natOfBytes (tapTweak ik m))
          (dataTweakScalar numsKey r') (natOfBytes (tapTweak ik' m')) := by
  obtain ⟨ik, k, hik, hk, rfl⟩ := ccvSpk_eq_some hr hm h
  obtain ⟨ik', k', hik', hk', hkk⟩ := ccvSpk_eq_some hr' hm' h'
  have hkk' : k' = k := (p2trScript_injective hkk).symm
  subst hkk'
  by_cases hst : (dataTweakScalar numsKey r, natOfBytes (tapTweak ik m)) =
      (dataTweakScalar numsKey r', natOfBytes (tapTweak ik' m'))
  · obtain ⟨hs, ht⟩ := Prod.mk.inj hst
    have hsha : Sha256.sha256 (numsKey ++ r) = Sha256.sha256 (numsKey ++ r') :=
      natOfBytes_injective (by rw [Sha256.sha256_length, Sha256.sha256_length]) hs
    by_cases hrr : r = r'
    · subst hrr
      rw [hik] at hik'
      cases hik'
      have htt : tapTweak ik m = tapTweak ik m' :=
        natOfBytes_injective (by rw [tapTweak_length, tapTweak_length]) ht
      by_cases hmm : m = m'
      · exact .inl ⟨rfl, hmm⟩
      · refine .inr (.inr (.inl ⟨ik, hik, ?_, htt⟩))
        intro he
        exact hmm (List.append_cancel_left he)
    · refine .inr (.inl ⟨?_, hsha⟩)
      intro he
      exact hrr (List.append_cancel_left he)
  · exact .inr (.inr (.inr ⟨ik, ik', hik, hik', hst, k', hk, hk'⟩))

/-- If the two computations exhibit no SHA-256 collision on the data-tweak
inputs, no `TapTweak` collision under the internal key, and no key-map
collision at their scalars, then equal `ccvSpk` scriptPubKeys give equal
state roots and script trees. -/
theorem ccvSpk_injective_of {r r' m m' spk : List UInt8} (hr : r ≠ []) (hr' : r' ≠ [])
    (hm : m.length = 32) (hm' : m'.length = 32) (h : ccvSpk r m = some spk)
    (h' : ccvSpk r' m' = some spk)
    (hsha : ¬ Collision Sha256.sha256 (numsKey ++ r) (numsKey ++ r'))
    (htap : ∀ ik, ccvInternalKey r = some ik →
      ¬ Collision (taggedHash "TapTweak") (ik ++ m) (ik ++ m'))
    (hkey : ∀ ik ik', ccvInternalKey r = some ik → ccvInternalKey r' = some ik' →
      ¬ KeyMapCollision (dataTweakScalar numsKey r) (natOfBytes (tapTweak ik m))
          (dataTweakScalar numsKey r') (natOfBytes (tapTweak ik' m'))) :
    r = r' ∧ m = m' := by
  rcases ccvSpk_eq_extract hr hr' hm hm' h h' with
    he | hc | ⟨ik, hik, hc⟩ | ⟨ik, ik', hik, hik', hc⟩
  · exact he
  · exact absurd hc hsha
  · exact absurd hc (htap ik hik)
  · exact absurd hc (hkey ik ik' hik hik')

end BtcLean.Script.Ext
