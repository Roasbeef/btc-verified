import LeanScript.Machine.Machine
import LeanScript.XOutput

/-!
  # A machine compiled to an extended Taproot tree

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  A `Compiled ops M` realises machine `M` on chain: one program leaf per
  label (`leaf ℓ`, an `XLeafSpec ops`), a script tree over labels (`tree`;
  its Merkle root `merkleRoot` names the rule set and is the same in every
  state), and, per label in the tree, two proof obligations:

  * `refines`: whenever the leaf accepts stack items with a log, for a spend
    of a coin that encodes `s` under the tree's root, with the output's
    internal key, and the log is part of a set of logs passing BIP 443's
    transaction-wide amount rule, then some argument makes the transition's
    guard true for the spend's offer and the transaction's outputs realise
    it, or the spend exhibits the instance's `Collision` (a disjunction of
    named hash collisions at the spend's inputs, such as a collision of the
    data tweak behind `ccvSpk`);
  * `complete`: when the transaction's outputs realise a transition and the
    instance's `Authorised` condition holds (who can sign, lock times), the
    instance's witness builder produces stack items the leaf accepts, with
    the log `log ℓ s a ctx`, under any weight covering the items.

  A state's output is the `XOutput` with internal key
  `tweakEmbedData NUMS (commit s)` (BIP 443's data tweak of the NUMS point)
  and the tree (`output`); `encodes_compile` shows that a coin encoding `s`
  is that output's `OP_1 <q>` for its compiled key `q`, given that `q` is
  true as a stack element (which every accepted spend shows).

  Checked claims:
  * `tweakEmbedData_nums_length`: the data-tweaked NUMS key is 32 bytes.
  * `encodes_compile`: a coin encoding a state pays `OP_1 <q>` for the
    compiled key of the state's output.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

/-- The offer a spend of a tapscript leaf makes with its stack items: keys
signed under the spend's checker for that leaf, revealed items, and the
lock times the transaction satisfies. -/
def spendOffer (script : List UInt8) (ctx : SpendContext) (annex : Option (List UInt8))
    (stack : List (List UInt8)) : Offer :=
  Offer.ofWitness
    (Env.tapscript (ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion script))))
    stack

/-- A machine compiled to a tree of extended program leaves, with the
refinement and completeness obligations of every leaf in the tree. -/
structure Compiled (ops : ExtOpcodes) (M : Machine) where
  /-- The program leaf of each label. -/
  leaf : M.Label → XLeafSpec ops
  /-- The script tree, over labels. -/
  tree : TapTree M.Label
  /-- The tree is at most 128 levels deep (BIP341). -/
  depth_le : tree.depth ≤ 128
  /-- The named hash collisions a spend through a leaf can exhibit, at the
  spend's inputs: label, state, spend and stack items. -/
  Collision : M.Label → M.State → SpendContext → List (List UInt8) → Prop
  /-- Builds the stack items (top first) spending a transition. -/
  witness : (ℓ : M.Label) → M.State → M.Arg ℓ → SpendContext → Signer →
    Option (List (List UInt8))
  /-- When the witness builder is guaranteed to succeed (who signs, lock
  times). -/
  Authorised : (ℓ : M.Label) → M.State → M.Arg ℓ → SpendContext → Signer → Prop
  /-- The log a transition's spend returns. -/
  log : (ℓ : M.Label) → M.State → M.Arg ℓ → SpendContext → List CcvEvent
  /-- Refinement: an accepted leaf run is a guarded, realised transition,
  or a named collision. -/
  refines : ∀ ℓ ∈ tree.leaves, ∀ (s : M.State) (flags : Flags) (ctx : SpendContext)
    (annex : Option (List UInt8)) (weight : Int) (internalKey : List UInt8)
    (stack : List (List UInt8)) (log : List CcvEvent) (coin : TxOut),
    (leaf ℓ).Pre flags → ctx.spentOutputs[ctx.index]? = some coin →
    M.Encodes (tree.root fun ℓ => (leaf ℓ).key) coin s →
    tweakEmbedData numsKey (M.commit s) = some internalKey →
    (leaf ℓ).Accepts flags ctx annex weight internalKey (tree.root fun ℓ => (leaf ℓ).key) stack
      log →
    (∃ logs, log ∈ logs ∧ ccvTxOk ctx.tx.body.outputs.val logs = true) →
    (∃ a, M.Guard ℓ s a (spendOffer (leaf ℓ).script ctx annex stack) ∧
      M.Realises (tree.root fun ℓ => (leaf ℓ).key) ℓ s a ctx.tx.body.outputs.val) ∨
    Collision ℓ s ctx stack
  /-- Completeness: a realised, authorised transition has stack items the
  leaf accepts with the transition's log. -/
  complete : ∀ ℓ ∈ tree.leaves, ∀ (s : M.State) (a : M.Arg ℓ) (flags : Flags)
    (ctx : SpendContext) (signer : Signer) (internalKey : List UInt8) (coin : TxOut),
    (leaf ℓ).Pre flags → ctx.spentOutputs[ctx.index]? = some coin →
    M.Encodes (tree.root fun ℓ => (leaf ℓ).key) coin s →
    tweakEmbedData numsKey (M.commit s) = some internalKey →
    M.Realises (tree.root fun ℓ => (leaf ℓ).key) ℓ s a ctx.tx.body.outputs.val →
    Authorised ℓ s a ctx signer →
    ∃ stack, witness ℓ s a ctx signer = some stack ∧
      ∀ weight : Int, (weightOf stack : Int) ≤ weight →
      (leaf ℓ).Side flags ctx none weight internalKey (tree.root fun ℓ => (leaf ℓ).key) stack ∧
      (leaf ℓ).Accepts flags ctx none weight internalKey (tree.root fun ℓ => (leaf ℓ).key) stack
        (log ℓ s a ctx)

namespace Compiled

variable {ops : ExtOpcodes} {M : Machine} (C : Compiled ops M)

/-- The Merkle root of the compiled tree: the same in every state. -/
def merkleRoot : List UInt8 := C.tree.root fun ℓ => (C.leaf ℓ).key

/-- The extended output of a state with internal key `internalKey`. -/
def output (internalKey : List UInt8) : XOutput ops := ⟨internalKey, C.tree.map C.leaf⟩

/-- The output's Merkle root is the compiled tree's. -/
theorem merkleRoot_output (internalKey : List UInt8) :
    (C.output internalKey).merkleRoot = C.merkleRoot := by
  simp only [output, XOutput.merkleRoot, merkleRoot, TapTree.root_map]
  rfl

/-- The output's leaves are the labels' leaves. -/
theorem leaves_output (internalKey : List UInt8) :
    (C.output internalKey).leaves = C.tree.leaves.map C.leaf := by
  simp [output, XOutput.leaves, TapTree.leaves_map]

/-- The output's leaves with paths are the labels' leaves with their
paths. -/
theorem paths_output (internalKey : List UInt8) :
    (C.output internalKey).paths =
      (C.tree.paths fun ℓ => (C.leaf ℓ).key).map fun p => (C.leaf p.1, p.2) := by
  simp only [output, XOutput.paths, TapTree.paths_map]
  rfl

/-- The compiled tree's Merkle root is 32 bytes. -/
theorem merkleRoot_length : C.merkleRoot.length = 32 := TapTree.root_length _ _

end Compiled

/-- A key tweaked by an explicit scalar is 32 bytes. -/
theorem embedScalar_length {pk ik : List UInt8} {t : Nat} (h : embedScalar pk t = some ik) :
    ik.length = 32 := by
  unfold embedScalar at h
  by_cases ht : t < Secp256k1.groupOrder
  · simp only [ht, ↓reduceIte] at h
    cases hp : Secp256k1.parseXOnly pk with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some P =>
      rw [hp] at h
      dsimp only at h
      cases hR : Secp256k1.Point.add P (Secp256k1.Point.smul t Secp256k1.Point.generator) with
      | infinity => rw [hR] at h; exact absurd h (by simp)
      | affine x y => rw [hR] at h; simp only [Option.some.injEq] at h; subst h; simp
  · simp only [ht, ↓reduceIte] at h; exact absurd h (by simp)

/-- BIP 443's data tweak of a 32-byte key is a 32-byte key. -/
theorem tweakEmbedData_length {pk data ik : List UInt8} (hpk : pk.length = 32)
    (h : tweakEmbedData pk data = some ik) : ik.length = 32 := by
  unfold tweakEmbedData at h
  by_cases hd : data = []
  · simp only [hd, ↓reduceIte, Option.some.injEq] at h; subst h; exact hpk
  · simp only [hd, ↓reduceIte] at h; exact embedScalar_length h

/-- BIP 443's data tweak of the NUMS key is a 32-byte key. -/
theorem tweakEmbedData_nums_length {r ik : List UInt8} (h : tweakEmbedData numsKey r = some ik) :
    ik.length = 32 :=
  tweakEmbedData_length numsKey_length h

namespace Compiled

variable {ops : ExtOpcodes} {M : Machine} (C : Compiled ops M)

/-- A coin that encodes a state pays `OP_1 <q>`, where the state's
internal key is the data-tweaked NUMS key and `q` its compiled output key,
provided `q` is true as a stack element. -/
theorem encodes_compile {coin : TxOut} {s : M.State} (h : M.Encodes C.merkleRoot coin s) :
    ∃ internalKey odd q, tweakEmbedData numsKey (M.commit s) = some internalKey ∧
      coin.scriptPubKey.code.val = TapOutput.scriptPubKey q ∧ q.length = 32 ∧
      (castToBool q = true → (C.output internalKey).compile = some (odd, q)) := by
  obtain ⟨hspk, -⟩ := h
  have hm := C.merkleRoot_length
  have hne : C.merkleRoot ≠ [] := by intro h; rw [h] at hm; cases hm
  unfold ccvSpk ccvKey at hspk
  cases hik : tweakEmbedData numsKey (M.commit s) with
  | none => simp [hik] at hspk
  | some ik =>
    simp only [hik, hne, ite_false, hm, ite_true] at hspk
    cases htw : Taproot.tweakPubKey ik C.merkleRoot with
    | none => simp [htw] at hspk
    | some p =>
      obtain ⟨odd, q⟩ := p
      simp only [htw, Option.map_some, Option.some.injEq] at hspk
      have hq := Taproot.tweakPubKey_outputKey_length htw
      refine ⟨ik, odd, q, rfl, hspk.symm, hq, fun htrue => ?_⟩
      have hik32 := tweakEmbedData_nums_length hik
      have hdepth : (C.output ik).toStock.depth ≤ Taproot.ControlBlock.maxPathLength := by
        simp only [XOutput.toStock, TapOutput.depth, output, TapTree.depth_map]
        exact C.depth_le
      have hroot : (C.output ik).toStock.merkleRoot = C.merkleRoot := by
        rw [XOutput.merkleRoot_toStock, merkleRoot_output]
      have hk : (C.output ik).toStock.internalKey = ik := rfl
      simp only [XOutput.compile, TapOutput.compile, TapOutput.wellFormed, hroot, hk]
      rw [htw]
      simp [hik32, hdepth, htrue]

end Compiled

end LeanScript
