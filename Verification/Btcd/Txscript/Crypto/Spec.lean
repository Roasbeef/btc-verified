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
  * `parseSignature`, kept in a historical section: btcec/v2.5.0's
    `ecdsa.parseSig`, which the fork used before commit `d423ffd`, for the
    witnesses of findings 3 to 5.

  Finding numbers are those of the findings register
  (`Verification/Btcd/findings.md`).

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
  * `parseLax_longForm`, `parseSignature_longForm`: a concrete signature with
    a long-form sequence length parses under Core's lax rules and was
    rejected by btcec's BER parser (finding 3); `parseLax_seqLength`,
    `parseSignature_seqLength` the same for a sequence length that
    disagrees with the content (finding 4).
  * `parseSignature_der_trailing`, `isStrict_trailing`: btcec's DER parser
    ignored a trailing byte that BIP66 rejects (finding 5).
  * `schnorrSigParses_of_verify`, `parseXOnly_isSome_of_verify`: a Lean
    Schnorr signature that verifies passes both of Go's parse checks.
  * `tweakPubKey_eq_some_iff`: `tweakPubKey` succeeds exactly when the key
    lifts, the tweak is below `n`, the tweaked point is finite, and then its
    result is the fork's serialisation; `outputKeyOfPoint_infinity` is what
    the fork returned at infinity before commit `ccd09aa` (finding 6).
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

/-! ### Historical: btcec's signature parser (fork commits before `d423ffd`)

Until fork commit `d423ffd` the engine parsed ECDSA signatures with btcec's
`ecdsa.parseSig` (`ECDSASignatureParsesBER`/`DER`). Those entry points are
gone; every signature now goes through the proved port `parseDERLax` of
Core's lax parser. The transcription `parseSignature` below is kept solely
for the witnesses of findings 3, 4 and 5 (the findings register), which
record where btcec's parser and Core's disagreed. Nothing else uses it. -/


/-- btcec/v2.5.0 `ecdsa.parseSig(sig, der)` (the old `ECDSASignatureParsesBER`/`DER`),
on the signature without its sighash byte, transcribed from the fork's doc
comments and the library source. `none` where the Go returns an error.

1. `L = len(sig) ≥ 8`; with `der`, also `L ≤ 72`.
2. `sig[0] = 0x30`; `total = sig[1] + 2` computed in `uint8` (so `0xfe` and
   `0xff` wrap to `0` and `1`), with `8 ≤ total ≤ L`; only the first `total`
   bytes are read.
3. `0x02`, `rLen` with `1 ≤ rLen ≤ total - 7`, then `rLen` bytes of `r`.
4. `0x02`, `sLen` with `1 ≤ sLen ≤ total - (rLen + 6)`, then `sLen` bytes of
   `s`, and `6 + rLen + sLen = total`.
5. With `der`, each integer encoding is canonical (`Der.minimalInteger`).
6. Each integer with leading zeros removed has at most 32 bytes and lies in
   `[1, n - 1]` (`Der.laxScalar`, which checks the 32 bytes and `< n`, plus
   nonzero). -/
def parseSignature (der : Bool) (sig : List UInt8) : Option (Nat × Nat) :=
  if sig.length < 8 ∨ (der = true ∧ 72 < sig.length) then none
  else
    match sig with
    | seqTag :: sl :: rest =>
      let total := (sl + 2).toNat
      if seqTag ≠ 0x30 ∨ sig.length < total ∨ total < 8 then none
      else
        match rest.take (total - 2) with
        | rTag :: rLenByte :: body =>
          let rLen := rLenByte.toNat
          if rTag ≠ 0x02 ∨ rLen = 0 ∨ total - 7 < rLen then none
          else
            let rBytes := body.take rLen
            match body.drop rLen with
            | sTag :: sLenByte :: sRest =>
              let sLen := sLenByte.toNat
              if sTag ≠ 0x02 ∨ sLen = 0 ∨ total - (rLen + 6) < sLen ∨
                  6 + rLen + sLen ≠ total then none
              else
                let sBytes := sRest.take sLen
                if der = true ∧ (Der.minimalInteger rBytes = false ∨
                    Der.minimalInteger sBytes = false) then none
                else
                  match Der.laxScalar rBytes, Der.laxScalar sBytes with
                  | some r, some s => if r = 0 ∨ s = 0 then none else some (r, s)
                  | _, _ => none
            | _ => none
        | _ => none
    | _ => none


/-- Finding 3's input: `30 81 06 02 01 01 02 01 01`, a DER-shaped `(1, 1)`
whose sequence length uses the long form `81 06`. -/
def longFormSig : List UInt8 := [0x30, 0x81, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01]

/-- Core's lax parser (the Lean rule) reads `longFormSig` as `(1, 1)`. -/
theorem parseLax_longForm : Der.parseLax longFormSig = some (1, 1) := by decide

/-- btcd's BER parser rejects `longFormSig`: `0x81 + 2 = 131` exceeds its
9 bytes. -/
theorem parseSignature_longForm : parseSignature false longFormSig = none := by decide

/-- Finding 4's input: `30 07 02 01 01 02 01 01 00`, an `(1, 1)` whose
sequence length `07` counts one byte more than the two integers. -/
def seqLengthSig : List UInt8 := [0x30, 0x07, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x00]

/-- Core's lax parser ignores the sequence length and reads `seqLengthSig` as
`(1, 1)`. -/
theorem parseLax_seqLength : Der.parseLax seqLengthSig = some (1, 1) := by decide

/-- btcd's BER parser rejects `seqLengthSig`: the integers end one byte
before `sig[1] + 2`. -/
theorem parseSignature_seqLength : parseSignature false seqLengthSig = none := by decide

/-- Finding 5's input: the strict DER `(1, 1)` signature followed by one
trailing zero byte. -/
def trailingSig : List UInt8 := [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x00]

/-- btcd's DER parser accepts `trailingSig` (it reads only `sig[1] + 2` bytes). -/
theorem parseSignature_der_trailing : parseSignature true trailingSig = some (1, 1) := by decide

/-- BIP66 (`Der.isStrict`) rejects `trailingSig`. -/
theorem isStrict_trailing : Der.isStrict trailingSig = false := by decide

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
`bytes(x(Q))` and whether `y(Q)` is odd. Since fork commit `ccd09aa` the
fork fails at infinity (`ErrTapTweakInfinity`); before it, Jacobian-to-affine
yielded `(0, 0)` there, which is the `infinity` case: 32 zero bytes, even. -/
def outputKeyOfPoint : Point → List UInt8 × Bool
  | infinity => (bytesOfNat 32 0, false)
  | affine x y => (bytesOfNat 32 x, y % 2 == 1)

/-- At the point at infinity the fork's serialisation is 32 zero bytes, even:
what the fork returned there before commit `ccd09aa` (finding 6; the Lean
`tweakPubKey` fails instead, as the fork now does). -/
theorem outputKeyOfPoint_infinity : outputKeyOfPoint infinity = (List.replicate 32 0, false) := by
  decide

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
