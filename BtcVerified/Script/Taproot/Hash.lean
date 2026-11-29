import BtcVerified.Crypto.Secp256k1.TaggedHash
import BtcVerified.Serialize.CompactSize
/-!
  # BIP341 tree hashes: `TapLeaf`, `TapBranch`, `TapTweak`

  A Taproot output commits to a tree of scripts through three BIP340 tagged
  hashes (BIP341, "Script validation rules" and "Constructing and spending
  Taproot outputs"):

  * a **leaf** is `hash_TapLeaf(v ‖ compact_size(size of s) ‖ s)` for a leaf
    version byte `v` and script bytes `s`;
  * a **branch** is `hash_TapBranch(a ‖ b)` of its two 32-byte children taken
    in lexicographic byte order (the smaller first), so a parent does not
    depend on the order its children are listed in;
  * the **tweak** of an internal x-only key `p` towards a merkle root `m` is
    `hash_TapTweak(p ‖ m)`. A key-path-only output uses the empty root, so the
    tweak is `hash_TapTweak(p)`.

  Walking a merkle path from a leaf hash upward is a left fold of the branch
  hash over the path elements (`merkleRootOfPath`).

  Hashes are kept as raw `List UInt8`, the representation `taggedHash`
  produces; each is proved to be 32 bytes.

  Checked claims:

  * `tapLeafHash_length`, `tapBranchHash_length`, `tapTweak_length`,
    `merkleRootOfPath_length`: every hash here is 32 bytes (a path's root is
    the leaf hash itself when the path is empty).
  * `bytesLe_total`, `bytesLe_antisymm`: byte-wise lexicographic `≤` is total
    and antisymmetric.
  * `tapBranchHash_comm`: a branch hash does not depend on the order of its
    two children.
-/

namespace BtcVerified.Script.Taproot

open BtcVerified.Serialize BtcVerified.Secp256k1

/-- Byte-wise lexicographic `≤` on byte strings, a proper prefix counting as
smaller (Python's `bytes` ordering, which BIP341's reference code uses). -/
def bytesLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then bytesLe as bs else false

/-- For any two byte strings, one is lexicographically at most the other. -/
theorem bytesLe_total : ∀ (xs ys : List UInt8), bytesLe xs ys = true ∨ bytesLe ys xs = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    simp only [bytesLe]
    by_cases hab : a < b
    · simp [hab]
    · by_cases heq : a = b
      · subst heq
        simpa using bytesLe_total as bs
      · have hba : b < a := by
          rw [UInt8.lt_iff_toNat_lt] at hab ⊢
          have : a.toNat ≠ b.toNat := fun h => heq (UInt8.toNat_inj.mp h)
          omega
        simp [hba]

/-- Two byte strings each lexicographically at most the other are equal. -/
theorem bytesLe_antisymm : ∀ {xs ys : List UInt8},
    bytesLe xs ys = true → bytesLe ys xs = true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bytesLe] at h
  | _ :: _, [], h, _ => by simp [bytesLe] at h
  | a :: as, b :: bs, h₁, h₂ => by
    simp only [bytesLe] at h₁ h₂
    by_cases hab : a < b
    · have hba : ¬ b < a := by
        rw [UInt8.lt_iff_toNat_lt] at hab ⊢; omega
      have hne : b ≠ a := fun h => by subst h; exact hba hab
      simp [hba, hne] at h₂
    · by_cases heq : a = b
      · subst heq
        simp only [hab, ite_false, ite_true] at h₁ h₂
        rw [bytesLe_antisymm h₁ h₂]
      · simp [hab, heq] at h₁

/-- BIP341 `TapLeaf` hash of a script under a leaf version:
`hash_TapLeaf(leafVersion ‖ compact_size(size of script) ‖ script)`. -/
def tapLeafHash (leafVersion : UInt8) (script : List UInt8) : List UInt8 :=
  taggedHash "TapLeaf"
    (leafVersion :: (CompactSize.encode (UInt64.ofNat script.length) ++ script))

/-- BIP341 `TapBranch` hash of two child hashes, taken in lexicographic
order: `hash_TapBranch(min(a, b) ‖ max(a, b))`. -/
def tapBranchHash (a b : List UInt8) : List UInt8 :=
  if bytesLe a b then taggedHash "TapBranch" (a ++ b) else taggedHash "TapBranch" (b ++ a)

/-- BIP341 `TapTweak` hash of an x-only internal key towards a merkle root:
`hash_TapTweak(internalKey ‖ merkleRoot)`; pass the empty root for an output
with no script tree. -/
def tapTweak (internalKey merkleRoot : List UInt8) : List UInt8 :=
  taggedHash "TapTweak" (internalKey ++ merkleRoot)

/-- The merkle root reached from a leaf hash by hashing in each path element
in turn, bottom-up (BIP341 `k_{j+1} = hash_TapBranch(k_j, e_j)` with sorted
children). -/
def merkleRootOfPath (leafHash : List UInt8) (path : List (List UInt8)) : List UInt8 :=
  path.foldl tapBranchHash leafHash

/-- A `TapLeaf` hash is 32 bytes. -/
theorem tapLeafHash_length (leafVersion : UInt8) (script : List UInt8) :
    (tapLeafHash leafVersion script).length = 32 :=
  taggedHash_length _ _

/-- A `TapBranch` hash is 32 bytes. -/
theorem tapBranchHash_length (a b : List UInt8) : (tapBranchHash a b).length = 32 := by
  unfold tapBranchHash; split <;> exact taggedHash_length _ _

/-- A `TapTweak` hash is 32 bytes. -/
theorem tapTweak_length (internalKey merkleRoot : List UInt8) :
    (tapTweak internalKey merkleRoot).length = 32 :=
  taggedHash_length _ _

/-- The root reached along a non-empty merkle path is 32 bytes, whatever the
leaf hash. -/
theorem merkleRootOfPath_length {path : List (List UInt8)} (leafHash : List UInt8)
    (h : path ≠ []) : (merkleRootOfPath leafHash path).length = 32 := by
  induction path generalizing leafHash with
  | nil => exact absurd rfl h
  | cons e path ih =>
    rcases path with _ | ⟨e', path⟩
    · exact tapBranchHash_length _ _
    · exact ih _ (List.cons_ne_nil _ _)

/-- The root reached from a 32-byte leaf hash along any merkle path is 32
bytes. -/
theorem merkleRootOfPath_length_of_length {leafHash : List UInt8} (path : List (List UInt8))
    (h : leafHash.length = 32) : (merkleRootOfPath leafHash path).length = 32 := by
  rcases path with _ | ⟨e, path⟩
  · exact h
  · exact merkleRootOfPath_length _ (List.cons_ne_nil _ _)

/-- Swapping the two children of a branch does not change its `TapBranch`
hash. -/
theorem tapBranchHash_comm (a b : List UInt8) : tapBranchHash a b = tapBranchHash b a := by
  unfold tapBranchHash
  by_cases hab : bytesLe a b = true <;> by_cases hba : bytesLe b a = true
  · rw [bytesLe_antisymm hab hba]
  · simp [hab, hba]
  · simp [hab, hba]
  · rcases bytesLe_total a b with h | h <;> simp_all

end BtcVerified.Script.Taproot
