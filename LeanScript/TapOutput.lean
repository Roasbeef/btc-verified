import LeanScript.TapTree
import LeanScript.LeafSpec

/-!
  # Taproot output descriptions and their compilation

  A `TapOutput exec` describes a whole Taproot output: an x-only internal
  key and, optionally, a script tree of any shape whose leaves are
  `LeafSpec exec`s (compiled conditions, foreign raw leaves, or hand-proved
  program leaves, all against the leaf execution rule `exec`). Nothing
  here depends on what the leaves are beyond their committed version and
  script.

  An output with no key path uses an internal key nobody can sign for:
  BIP341's nothing-up-my-sleeve point (`numsKey`), or that point tweaked by
  32 bytes of data (`numsTweakedKey`, `x(H + int(data)⋅G)`), which lets the
  internal key depend on protocol state while the tree, and so the merkle
  root, is shared across states (`unspendable`). That such a key path is
  unspendable is a cryptographic assumption (nobody knows the discrete
  logarithm of `H`); theorems that need it take it as a hypothesis.

  Compiling a description gives
  * its merkle root (`merkleRoot`, BIP341 tagged hashes via
    `BtcLean.Script.Taproot`; empty for a key-path-only output),
  * its tweaked output key and parity (`compile`, `tweakPubKey` with the
    root — the executable BIP341 `taproot_tweak_pubkey` the spend rule
    itself checks against),
  * its `scriptPubKey` (`OP_1 <32-byte output key>`),
  * and for each leaf its control block (`controls`): the leaf version with
    the output key's parity bit, the internal key, and the leaf's merkle
    path.

  `compile` succeeds only for a well-formed description (32-byte internal
  key, well-formed leaves, depth at most 128) whose tweak succeeds and whose
  output key is true as a stack element: Bitcoin Core runs the scriptPubKey
  `OP_1 <q>` as a script before treating it as a witness program, and an
  output key that is zero (or negative zero) as a number would leave a false
  top and make the output unspendable.

  `CommitmentBinding` is the cryptographic hypothesis the completeness
  direction of the output-level theorem rests on, stated only about the
  output's own inputs: no other (internal key, merkle root) pair tweaks to
  the same output key, and no tagged-hash input of the tree has a second
  preimage. Both are standard consequences of the tagged hash behaving as a
  random oracle; neither is assumed globally (see `BtcLean/Crypto/README.md`).

  Checked claims:
  * `chunks_of_forall_length`, `flatten_chunks`: cutting a concatenation of
    32-byte strings into 32-byte chunks recovers them, and conversely.
  * `parse_controlBlock`: a control block built from a usable leaf version,
    a parity, a 32-byte internal key and at most 128 path elements of 32
    bytes parses back to exactly those fields.
  * `eq_controlBlock_of_parse`: every control block that parses is the one
    built from its parsed fields.
  * `merkleRoot_unspendable`: an output built by `unspendable` commits to
    its tree's root whatever the data tweaking its internal key.
  * `controlBlock_head_ne_annexTag`: a control block of a usable leaf
    version never starts with the annex tag.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Taproot

/-- A Taproot output: an x-only internal key and an optional script tree,
against a leaf execution rule. -/
structure TapOutput (exec : LeafExec) where
  /-- The 32-byte x-only internal key (the key-path key before tweaking). -/
  internalKey : List UInt8
  /-- The script tree, or none for an output spendable only by key. -/
  tree : Option (TapTree (LeafSpec exec))

namespace TapOutput

/-- BIP341's nothing-up-my-sleeve x-only key `H`, the x coordinate of the
SHA-256 of the uncompressed generator encoding, lifted to the curve: an
internal key for outputs with no key path. -/
def numsKey : List UInt8 :=
  [0x50, 0x92, 0x9b, 0x74, 0xc1, 0xa0, 0x49, 0x54, 0xb7, 0x8b, 0x4b, 0x60, 0x35, 0xe9, 0x7a,
    0x5e, 0x07, 0x8a, 0x5a, 0x0f, 0x28, 0xec, 0x96, 0xd5, 0x47, 0xbf, 0xee, 0x9a, 0xce, 0x80,
    0x3a, 0xc0]

open BtcLean.Secp256k1 BtcLean.Secp256k1.Point in
/-- The x-only key `x(H + int(data)⋅G)`: the nothing-up-my-sleeve point
tweaked by 32 bytes of data (a hash of protocol state, say). `none` when
the data is not below the group order or the sum is the point at
infinity. -/
def numsTweakedKey (data : List UInt8) : Option (List UInt8) :=
  match parseXOnly numsKey with
  | none => none
  | some H =>
    let t := natOfBytes data
    if t < groupOrder then
      match add H (smul t generator) with
      | infinity => none
      | affine x _ => some (bytesOfNat 32 x)
    else none

variable {exec : LeafExec}

/-- An output with no usable key path: internal key the nothing-up-my-sleeve
point tweaked by data, over a tree that does not depend on the data. -/
def unspendable (data : List UInt8) (tree : Option (TapTree (LeafSpec exec))) :
    Option (TapOutput exec) :=
  (numsTweakedKey data).map fun key => ⟨key, tree⟩

/-- The leaves of an output, left to right (none without a tree). -/
def leaves (d : TapOutput exec) : List (LeafSpec exec) :=
  match d.tree with
  | none => []
  | some t => t.leaves

/-- The merkle root an output commits to: the tree's root, or empty without
a tree. -/
def merkleRoot (d : TapOutput exec) : List UInt8 :=
  match d.tree with
  | none => []
  | some t => t.root (LeafSpec.key)

/-- Each leaf of an output with its merkle path. -/
def paths (d : TapOutput exec) : List (LeafSpec exec × List (List UInt8)) :=
  match d.tree with
  | none => []
  | some t => t.paths (LeafSpec.key)

/-- Every tagged-hash input of an output's tree. -/
def hashInputs (d : TapOutput exec) : List (String × List UInt8) :=
  match d.tree with
  | none => []
  | some t => t.hashInputs (LeafSpec.key)

/-- The depth of an output's tree (0 without a tree). -/
def depth (d : TapOutput exec) : Nat :=
  match d.tree with
  | none => 0
  | some t => t.depth

/-- Whether an output description is well formed: a 32-byte internal key
and a tree no deeper than BIP341's 128 levels. -/
def wellFormed (d : TapOutput exec) : Bool :=
  d.internalKey.length == 32 && decide (d.depth ≤ ControlBlock.maxPathLength)

/-- Compile an output description: the parity and 32-byte x-only output key
of the internal key tweaked towards the merkle root, when the description is
well formed, the tweak succeeds, and the output key is true as a stack
element. -/
def compile (d : TapOutput exec) : Option (Bool × List UInt8) :=
  if d.wellFormed then
    match tweakPubKey d.internalKey (d.merkleRoot) with
    | some (odd, q) => if castToBool q then some (odd, q) else none
    | none => none
  else none

/-- The scriptPubKey of a Taproot output key: `OP_1 <32 bytes>`. -/
def scriptPubKey (outputKey : List UInt8) : List UInt8 := 0x51 :: 0x20 :: outputKey

/-- The first byte of a control block: the leaf version with the output
key's parity as its low bit. -/
def controlByte (version : UInt8) (odd : Bool) : UInt8 := if odd then version ||| 1 else version

/-- The BIP341 control block for a leaf version, parity, internal key and
merkle path. -/
def controlBlock (version : UInt8) (odd : Bool) (internalKey : List UInt8)
    (path : List (List UInt8)) : List UInt8 :=
  controlByte version odd :: (internalKey ++ path.flatten)

/-- Each leaf of an output with its control block, for the output key's
parity. -/
def controls (d : TapOutput exec) (odd : Bool) : List (LeafSpec exec × List UInt8) :=
  (d.paths).map fun p => (p.1, controlBlock p.1.version odd d.internalKey p.2)

/-- The x-only output key an (internal key, merkle root) pair tweaks to. -/
def tweakedKeyOf (x : List UInt8 × List UInt8) : Option (List UInt8) :=
  (tweakPubKey x.1 x.2).map Prod.snd

/-- The cryptographic hypothesis of the completeness direction, stated only
at the output's own inputs: no other (internal key, merkle root) pair tweaks
to the output key, and no tagged-hash input of the tree has a second
preimage. -/
def CommitmentBinding (d : TapOutput exec) : Prop :=
  (∀ x, tweakedKeyOf x = tweakedKeyOf (d.internalKey, d.merkleRoot) →
      x = (d.internalKey, d.merkleRoot)) ∧
    ∀ x ∈ d.hashInputs, ∀ y, TapTree.taggedHashOf y = TapTree.taggedHashOf x → y = x

/-! ## Control-block bytes -/

/-- Cutting the concatenation of strings of length `n` into `n`-byte chunks
recovers them. -/
theorem chunks_of_forall_length {n : Nat} :
    ∀ {path : List (List UInt8)}, (∀ e ∈ path, e.length = n) →
      (List.range path.length).map (fun j => (path.flatten.drop (n * j)).take n) = path
  | [], _ => rfl
  | e :: rest, h => by
    have he : e.length = n := h e (by simp)
    have ih := chunks_of_forall_length (path := rest) fun x hx => h x (by simp [hx])
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [← he]
    · refine Eq.trans (List.map_congr_left fun j _ => ?_) ih
      simp only [Function.comp_apply, Nat.succ_eq_add_one, List.flatten_cons]
      rw [show n * (j + 1) = e.length + n * j by rw [he]; ring, List.drop_append]
      simp [List.drop_eq_nil_of_le (show e.length ≤ e.length + n * j by omega)]

/-- Concatenating the `n`-byte chunks of a string of length `n * m`
recovers it. -/
theorem flatten_chunks {n : Nat} :
    ∀ {m : Nat} {l : List UInt8}, l.length = n * m →
      ((List.range m).map (fun j => (l.drop (n * j)).take n)).flatten = l
  | 0, l, h => by simp at h; simp [List.eq_nil_of_length_eq_zero (by simpa using h)]
  | m + 1, l, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have ih := flatten_chunks (m := m) (l := l.drop n) (by simp [h]; ring_nf; omega)
    have : (List.map ((fun j => List.take n (List.drop (n * j) l)) ∘ Nat.succ)
        (List.range m)) = (List.range m).map (fun j => ((l.drop n).drop (n * j)).take n) := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, List.drop_drop]
      congr 2; rw [Nat.succ_eq_add_one]; ring
    rw [this, ih]
    simp

private theorem controlByte_fields :
    ∀ v : UInt8, v &&& 0xfe = v → ∀ odd : Bool,
      controlByte v odd &&& 0xfe = v ∧ (controlByte v odd &&& 1 == 1) = odd := by
  intro v hv odd
  cases odd <;> simp only [controlByte, Bool.false_eq_true, ite_false, ite_true] <;> bv_decide

private theorem controlByte_of_fields :
    ∀ b : UInt8, controlByte (b &&& 0xfe) (b &&& 1 == 1) = b := by
  intro b
  unfold controlByte
  split <;> bv_decide

private theorem controlByte_ne_annexTag :
    ∀ v : UInt8, validLeafVersion v = true → ∀ odd : Bool, controlByte v odd ≠ annexTag := by
  intro v hv odd
  simp only [validLeafVersion, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hv
  obtain ⟨h₁, h₂⟩ := hv
  cases odd <;> simp only [controlByte, annexTag, Bool.false_eq_true, ite_false, ite_true] <;>
    bv_decide

/-- A control block of a usable leaf version never starts with the annex
tag `0x50`. -/
theorem controlBlock_head_ne_annexTag {v : UInt8} (hv : validLeafVersion v = true)
    (odd : Bool) (internalKey : List UInt8) (path : List (List UInt8)) :
    (controlBlock v odd internalKey path).head? ≠ some annexTag := by
  simp [controlBlock, controlByte_ne_annexTag v hv odd]

/-- A usable leaf version is even. -/
theorem land_fe_of_validVersion {v : UInt8} (hv : validLeafVersion v = true) :
    v &&& 0xfe = v := by
  simp only [validLeafVersion, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1

/-- A control block built from an even leaf version, a parity, a 32-byte
internal key and at most 128 path elements of 32 bytes parses back to
exactly those fields. -/
theorem parse_controlBlock {v : UInt8} (hv : v &&& 0xfe = v) (odd : Bool)
    {internalKey : List UInt8} (hk : internalKey.length = 32) {path : List (List UInt8)}
    (hpath : ∀ e ∈ path, e.length = 32) (hdepth : path.length ≤ ControlBlock.maxPathLength) :
    ControlBlock.parse (controlBlock v odd internalKey path) =
      some ⟨v, odd, internalKey, path⟩ := by
  have hflat : path.flatten.length = 32 * path.length := by
    rw [List.length_flatten]
    have : path.map List.length = List.replicate path.length 32 := by
      rw [List.eq_replicate_iff]; simp only [List.length_map, List.mem_map, true_and]
      rintro _ ⟨e, he, rfl⟩; exact hpath e he
    rw [this, List.sum_replicate, smul_eq_mul, mul_comm]
  have hlen : (controlBlock v odd internalKey path).length = 33 + 32 * path.length := by
    simp [controlBlock, hk, hflat]; omega
  have hvalid : ControlBlock.ValidLength (controlBlock v odd internalKey path).length :=
    (ControlBlock.validLength_iff _).mpr ⟨path.length, hdepth, hlen⟩
  unfold ControlBlock.parse
  rw [ite_eq_left_iff.mpr (fun h => absurd hvalid h), hlen]
  simp only [controlBlock]
  obtain ⟨h₁, h₂⟩ := controlByte_fields v hv odd
  have hm : (33 + 32 * path.length - 33) / 32 = path.length := by omega
  rw [hm, List.take_left' hk, List.drop_left' hk, h₁, h₂]
  simp only [Option.some.injEq, ControlBlock.mk.injEq, true_and]
  exact chunks_of_forall_length hpath

/-- Every control block that parses is the one built from its parsed leaf
version, parity, internal key and path. -/
theorem eq_controlBlock_of_parse {control : List UInt8} {cb : ControlBlock}
    (h : ControlBlock.parse control = some cb) :
    control = controlBlock cb.leafVersion cb.outputKeyOddY cb.internalKey cb.path := by
  have hlen := ControlBlock.parse_path_length h
  unfold ControlBlock.parse at h
  split_ifs at h with hv
  rcases control with _ | ⟨first, rest⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [controlBlock, controlByte_of_fields, List.cons.injEq, true_and]
    simp only [List.length_map, List.length_range, List.length_cons] at hlen
    have hdrop : (rest.drop 32).length = 32 * ((rest.length + 1 - 33) / 32) := by
      simp only [List.length_drop]; omega
    simp only [List.length_cons]
    rw [flatten_chunks hdrop, List.take_append_drop]

/-- An output built by `unspendable` commits to its tree's root, whatever
the data tweaking its internal key. -/
theorem merkleRoot_unspendable {data : List UInt8} {tree : Option (TapTree (LeafSpec exec))}
    {d : TapOutput exec} (h : unspendable data tree = some d) :
    d.merkleRoot = (⟨[], tree⟩ : TapOutput exec).merkleRoot := by
  simp only [unspendable, Option.map_eq_some_iff] at h
  obtain ⟨key, -, rfl⟩ := h
  rfl

end TapOutput

end LeanScript
