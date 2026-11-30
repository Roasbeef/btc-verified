import BtcVerified.Crypto.Secp256k1.Ecdsa
import BtcVerified.Crypto.Secp256k1.Schnorr
import BtcVerified.Crypto.Sha1
import BtcVerified.Crypto.Hash160
import BtcVerified.Script.Taproot.Tweak

/-!
  # The fork's cryptographic boundary as Lean functions

  `txscript/internal/scriptcrypto` (btcd fork, commit c0e786e) documents the
  exact accept/reject behaviour of every primitive it exposes. Most of them
  are already Lean definitions in `BtcVerified`: `parseSec1`, `parseXOnly`,
  `Schnorr.verify`, `Ecdsa.verify`, `Der.parseLax`, `Taproot.tapTweak`, the
  hashes. This module adds the few the contracts and triples are stated
  against, and proves where they meet the Lean rule.

  * `scalarInRange`, `laxSignatureBytes`, `ecdsaSignatureParses`: what the
    fork's `ScalarInRange`, `parseDERLax` and `ECDSASignatureParses` return,
    in terms of `Der.parseLax` (proved for the Go bodies in `ScalarRange.lean`
    and `LaxDer.lean`).
  * `ecdsaVerifyRS pubKey hash r s`: the trusted leaf `ECDSAVerifyRS`, SEC1
    key parse then textbook `Ecdsa.verify` with the `s` as given.
  * `outputKeyOfPoint`: how the fork serialises a finite `Q = P + t⋅G`.

  Checked claims:
  * `taggedHash_eq_taggedHashBytes`: the Lean BIP340 tagged hash on a
    `String` tag is the byte-tag construction the Go uses on the tag's UTF-8
    bytes.
  * `scalarBelowOrder_eq`, `scalarInRange_eq`: the 32-byte range checks are
    `length = 32 ∧ natOfBytes < n` and `length = 32 ∧ 1 ≤ natOfBytes < n`.
  * `scalarInRange_bytesOfNat`, `normalizeS_mem`: on the 32-byte encoding of
    a value below `n` the range check is "nonzero"; low-S normalisation
    keeps `[1, n - 1]`.
  * `verifyEncoded_false_eq`: for a 32-byte hash, `Ecdsa.verifyEncoded false`
    is the lax parse with both values nonzero followed by `ecdsaVerifyRS` on
    the normalised `s`, the fork's `ECDSAVerify` flow. No group-law fact is
    needed: the Go normalises `s` itself.
  * `schnorrSigParses_of_verify`, `parseXOnly_isSome_of_verify`: a Lean
    Schnorr signature that verifies passes both of Go's parse checks.
  * `tweakPubKey_eq_some_iff`: `tweakPubKey` succeeds exactly when the key
    lifts, the tweak is below `n`, the tweaked point is finite, and then its
    result is the fork's serialisation.
-/

namespace BtcVerified.Btcd.ScriptCrypto

open BtcVerified.Secp256k1 BtcVerified.Secp256k1.Point

/-! ### Hashes -/

/-- The BIP340 tagged hash `SHA256(SHA256(tag) ‖ SHA256(tag) ‖ msg)` with the
tag given as raw bytes, as `chainhash.TaggedHash` takes it. -/
def taggedHashBytes (tag msg : List UInt8) : List UInt8 :=
  Sha256.sha256 (Sha256.sha256 tag ++ Sha256.sha256 tag ++ msg)

/-- The Lean tagged hash of a `String` tag is the byte-tag tagged hash of the
tag's UTF-8 bytes. -/
theorem taggedHash_eq_taggedHashBytes (tag : String) (msg : List UInt8) :
    taggedHash tag msg = taggedHashBytes tag.toUTF8.toList msg := rfl

/-- The UTF-8 bytes of the tag `"TapTweak"` (`chainhash.TagTapTweak`). -/
def tapTweakTag : List UInt8 := "TapTweak".toUTF8.toList

/-- `Taproot.tapTweak` is the byte-tag tagged hash under `tapTweakTag` of the
internal key followed by the merkle root. -/
theorem tapTweak_eq_taggedHashBytes (internalKey merkleRoot : List UInt8) :
    Script.Taproot.tapTweak internalKey merkleRoot =
      taggedHashBytes tapTweakTag (internalKey ++ merkleRoot) := rfl

/-! ### Scalars -/

/-- `ScalarBelowOrder`: a 32-byte big-endian integer strictly below the group
order `n`; every other length is rejected. -/
def scalarBelowOrder (b : List UInt8) : Bool :=
  b.length == 32 && decide (natOfBytes b < groupOrder)

/-- The group order as 32 big-endian bytes (the fork's `groupOrder` array). -/
def groupOrderBytes : List UInt8 := bytesOfNat 32 groupOrder

/-- `scalarBelowOrder b` holds exactly when `b` has 32 bytes and reads as a
number below `n`. -/
theorem scalarBelowOrder_eq (b : List UInt8) :
    scalarBelowOrder b = true ↔ b.length = 32 ∧ natOfBytes b < groupOrder := by
  simp [scalarBelowOrder]

/-- `groupOrderBytes` is the fork's array literal `groupOrder`, byte for byte. -/
theorem groupOrderBytes_eq : groupOrderBytes =
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
     0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41,
     0x41] := by decide

/-- `groupOrderBytes` has 32 bytes. -/
theorem groupOrderBytes_length : groupOrderBytes.length = 32 := bytesOfNat_length _ _

/-- `groupOrderBytes` reads as the group order. -/
theorem natOfBytes_groupOrderBytes : natOfBytes groupOrderBytes = groupOrder :=
  natOfBytes_bytesOfNat (by decide)

/-- Reading `p ++ l` big-endian shifts `p`'s value past `l`. -/
theorem natOfBytes_append (p l : List UInt8) :
    natOfBytes (p ++ l) = natOfBytes p * 256 ^ l.length + natOfBytes l := by
  rw [natOfBytes, List.foldl_append, Der.foldl_natOfBytes_eq]
  rfl

/-- Big-endian strings of the same length sharing a prefix compare as their
first differing bytes: `p ++ x :: r₁ < p ++ y :: r₂` exactly when `x < y`. -/
theorem natOfBytes_append_cons_lt_iff (p r₁ r₂ : List UInt8) {x y : UInt8} (hxy : x ≠ y)
    (hl : r₁.length = r₂.length) :
    natOfBytes (p ++ x :: r₁) < natOfBytes (p ++ y :: r₂) ↔ x < y := by
  rw [natOfBytes_append, natOfBytes_append, Der.natOfBytes_cons, Der.natOfBytes_cons,
    List.length_cons, List.length_cons, ← hl]
  have h₁ := natOfBytes_lt r₁
  have h₂ := natOfBytes_lt r₂
  rw [← hl] at h₂
  generalize natOfBytes p = a
  generalize natOfBytes r₁ = u at *
  generalize natOfBytes r₂ = v at *
  generalize hB : 256 ^ r₁.length = B at *
  have hxy' : x.toNat ≠ y.toNat := fun h => hxy (UInt8.toNat_inj.mp h)
  rw [UInt8.lt_iff_toNat_lt, pow_succ, hB]
  constructor
  · intro h
    by_contra hge
    have hlt : y.toNat < x.toNat := by omega
    have : (y.toNat + 1) * B ≤ x.toNat * B := Nat.mul_le_mul_right _ hlt
    nlinarith
  · intro hlt
    have : (x.toNat + 1) * B ≤ y.toNat * B := Nat.mul_le_mul_right _ hlt
    nlinarith

/-- Indexed form: two byte strings of the same length that agree before
position `i` and hold different bytes `x`, `y` at `i` compare as `x` and `y`. -/
theorem natOfBytes_lt_iff_of_getElem? {b g : List UInt8} {i : Nat} {x y : UInt8}
    (hl : b.length = g.length) (hpre : ∀ j < i, b[j]? = g[j]?) (hx : b[i]? = some x)
    (hy : g[i]? = some y) (hne : x ≠ y) :
    natOfBytes b < natOfBytes g ↔ x < y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hy
  have htake : b.take i = g.take i := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hj
    · exact hpre j hj
    · rfl
  have hb : b = b.take i ++ b[i] :: b.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hg : g = g.take i ++ g[i] :: g.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
  have key := natOfBytes_append_cons_lt_iff (g.take i) (b.drop (i + 1)) (g.drop (i + 1)) hne
    (by simp [hl])
  rw [← htake, ← hb, htake, ← hg] at key
  exact key

/-- Re-encoding a byte string's big-endian value at its own length returns
the string. -/
theorem bytesOfNat_natOfBytes (l : List UInt8) : bytesOfNat l.length (natOfBytes l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, bytesOfNat, natOfBytes_append_singleton]
    have hb := b.toNat_lt
    rw [show (natOfBytes l * 256 + b.toNat) / 256 = natOfBytes l by omega,
      show (natOfBytes l * 256 + b.toNat) % 256 = b.toNat by omega, ih]
    simp

/-- Two byte strings of the same length that agree at every position are
equal. -/
theorem eq_of_getElem?_eq {b g : List UInt8} (hl : b.length = g.length)
    (h : ∀ j < b.length, b[j]? = g[j]?) : b = g := by
  apply List.ext_getElem? ; intro j
  by_cases hj : j < b.length
  · exact h j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ### ECDSA -/

/-- `ScalarInRange`: a 32-byte big-endian integer in `[1, n - 1]`; every other
length is rejected. -/
def scalarInRange (b : List UInt8) : Bool :=
  b.length == 32 && decide (1 ≤ natOfBytes b) && decide (natOfBytes b < groupOrder)

/-- `scalarInRange b` holds exactly when `b` has 32 bytes and reads as a
number in `[1, n - 1]`. -/
theorem scalarInRange_eq (b : List UInt8) :
    scalarInRange b = true ↔ b.length = 32 ∧ 1 ≤ natOfBytes b ∧ natOfBytes b < groupOrder := by
  simp [scalarInRange, and_assoc]

/-- The three fields `(r, s, parsed)` of the fork's `laxSignature` for a lax
parse result: `none` is the zero struct (`r = s = 0`, not parsed); `(r, s)` is
the two values as 32 big-endian bytes, parsed. Every pair `Der.parseLax`
returns is below `n`, so the 32-byte encodings lose nothing. -/
def laxSignatureBytes : Option (Nat × Nat) → List UInt8 × List UInt8 × Bool
  | none => (bytesOfNat 32 0, bytesOfNat 32 0, false)
  | some (r, s) => (bytesOfNat 32 r, bytesOfNat 32 s, true)

/-- The fork's `ECDSASignatureParses`: the lax parse succeeds and both values
are nonzero (and so, being lax values, in `[1, n - 1]`). -/
def ecdsaSignatureParses (sig : List UInt8) : Bool :=
  match Der.parseLax sig with
  | some (r, s) => decide (0 < r) && decide (0 < s)
  | none => false

/-- The trusted leaf `ECDSAVerifyRS(pubKey, hash, r, s)` on the values `r`,
`s`: the SEC1 key parses, and textbook ECDSA accepts `(r, s)` on
`e = int(hash) mod n`, with `s` as given. -/
def ecdsaVerifyRS (pubKey hash : List UInt8) (r s : Nat) : Bool :=
  match parseSec1 pubKey with
  | some P => Ecdsa.verify P (natOfBytes hash) r s
  | none => false

/-- A 32-byte encoding of a value below `n` reads as a value in `[1, n - 1]`
exactly when the value is nonzero. -/
theorem scalarInRange_bytesOfNat {x : Nat} (hx : x < groupOrder) :
    scalarInRange (bytesOfNat 32 x) = decide (0 < x) := by
  have hn : groupOrder < 256 ^ 32 := by decide
  rw [scalarInRange, bytesOfNat_length, natOfBytes_bytesOfNat (by omega)]
  by_cases h : 0 < x <;> simp [h, hx] <;> omega

/-- Low-S normalisation keeps a value in `[1, n - 1]` in that range. -/
theorem normalizeS_mem {s : Nat} (h0 : 0 < s) (hs : s < groupOrder) :
    0 < Ecdsa.normalizeS s ∧ Ecdsa.normalizeS s < groupOrder := by
  unfold Ecdsa.normalizeS
  split_ifs <;> omega

/-- For a 32-byte hash, the Lean rule's `Ecdsa.verifyEncoded false` is the
fork's `ECDSAVerify` flow: the lax parse succeeds with `r` and `s` nonzero,
and the trusted leaf accepts `r` with `s` normalised to low-S. -/
theorem verifyEncoded_false_eq (pubKey sig hash : List UInt8) (hlen : hash.length = 32) :
    Ecdsa.verifyEncoded false pubKey sig hash =
      match Der.parseLax sig with
      | some (r, s) =>
        (decide (0 < r) && decide (0 < s)) && ecdsaVerifyRS pubKey hash r (Ecdsa.normalizeS s)
      | none => false := by
  unfold Ecdsa.verifyEncoded ecdsaVerifyRS
  rw [ite_eq_left hlen]
  cases hP : parseSec1 pubKey with
  | none => cases Der.parseLax sig <;> simp
  | some P =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases Der.parseLax sig with
    | none => rfl
    | some rs =>
      obtain ⟨r, s⟩ := rs
      simp only [Ecdsa.verifyLowS]
      by_cases hr : 0 < r
      · by_cases hs : 0 < s
        · simp [hr, hs]
        · obtain rfl : s = 0 := by omega
          simp [Ecdsa.normalizeS, Ecdsa.verify_eq_false_of_s_eq_zero]
      · obtain rfl : r = 0 := by omega
        simp [Ecdsa.verify_eq_false_of_r_eq_zero]

/-! ### Schnorr -/

/-- `SchnorrSignatureParse` accepts: 64 bytes, `r = int(sig[0:32]) < p` and
`s = int(sig[32:64]) < n` (BIP340 steps 2–3). -/
def schnorrSigParses (sig : List UInt8) : Bool :=
  sig.length == 64 && decide (natOfBytes (sig.take 32) < fieldPrime) &&
    decide (natOfBytes (sig.drop 32) < groupOrder)

/-- A BIP340 signature that verifies passes `SchnorrSignatureParse`'s checks. -/
theorem schnorrSigParses_of_verify {pubkey msg sig : List UInt8}
    (h : Schnorr.verify pubkey msg sig = true) : schnorrSigParses sig = true := by
  unfold Schnorr.verify at h
  split_ifs at h with hlen
  · split at h
    · simp at h
    · dsimp only at h
      split_ifs at h with hrs
      simp [schnorrSigParses, hlen.2, hrs.1, hrs.2]

/-- A BIP340 signature that verifies has a public key that `parseXOnly`
accepts. -/
theorem parseXOnly_isSome_of_verify {pubkey msg sig : List UInt8}
    (h : Schnorr.verify pubkey msg sig = true) : (parseXOnly pubkey).isSome = true := by
  unfold Schnorr.verify at h
  split_ifs at h with hlen
  · split at h
    · simp at h
    · rename_i P hP
      simp [parseXOnly, hlen.1, hP]

/-! ### Taproot -/

/-- The fork's serialisation of `Q = P + t⋅G` in `taprootOutputKeyFromTweak`:
`bytes(x(Q))` and whether `y(Q)` is odd. The fork fails at infinity with
`ErrTapTweakInfinity`, per BIP341 (fork commit `ccd09aa`), so the contracts use
only the finite case; the `infinity` value, 32 zero bytes and even, keeps the
function total. -/
def outputKeyOfPoint : Point → List UInt8 × Bool
  | infinity => (bytesOfNat 32 0, false)
  | affine x y => (bytesOfNat 32 x, y % 2 == 1)

/-- `tweakPubKey` returns `(odd, key)` exactly when the internal key lifts to
`P`, the tweak `t` is below `n`, `P + t⋅G` is finite, and the fork's
serialisation of `P + t⋅G` is `(key, odd)`. -/
theorem tweakPubKey_eq_some_iff (internalKey merkleRoot : List UInt8) (odd : Bool)
    (key : List UInt8) :
    Script.Taproot.tweakPubKey internalKey merkleRoot = some (odd, key) ↔
      ∃ P, parseXOnly internalKey = some P ∧
        natOfBytes (Script.Taproot.tapTweak internalKey merkleRoot) < groupOrder ∧
        add P (smul (natOfBytes (Script.Taproot.tapTweak internalKey merkleRoot)) generator) ≠
          infinity ∧
        outputKeyOfPoint (add P
          (smul (natOfBytes (Script.Taproot.tapTweak internalKey merkleRoot)) generator)) =
          (key, odd) := by
  unfold Script.Taproot.tweakPubKey
  cases hP : parseXOnly internalKey with
  | none => simp
  | some P =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases ht : natOfBytes (Script.Taproot.tapTweak internalKey merkleRoot) < groupOrder
    · simp only [ht, ↓reduceIte, true_and]
      split
      · rename_i hQ; simp [hQ]
      · rename_i x y hQ
        simp [hQ, outputKeyOfPoint, eq_comm, and_comm]
    · simp [ht]

end BtcVerified.Btcd.ScriptCrypto
