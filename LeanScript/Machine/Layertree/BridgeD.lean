import LeanScript.Machine.Layertree.TreeD
import LeanScript.Machine.Layertree.ExitLeafD
import LeanScript.Machine.Layertree.Bridge

/-!
  # From the depth-`d` `EXIT_1` leaf's meaning to the tree model

  A level witness `(sh, dir, c)` is the sibling node `⟨sh, c⟩` on the side
  `dir` names (`wpath`), and the witness's position has `dir`'s bits
  (`posW`). For sums below `2 ^ 31` the script's folds are the model's
  (`levelsAcc_eq`); equal folds along the same bits give equal start nodes
  and siblings, or a node collision (`path_matchD`); and folds respect
  agreement of hashes and sums modulo `2 ^ 64` (`foldPath_eqv`).

  Checked claims:
  * `levelsAcc_eq`, `pathOf_bits_posW`, `posW_lt`, `path_matchD`,
    `foldPath_eqv`, `levelsOK_of_bound`, `levelsWitness_item_le`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- A path's level witnesses as sibling nodes and sides. -/
def wpath (ws : List (List UInt8 × List UInt8 × Nat)) : List (Node × Bool) :=
  ws.map fun w => (⟨w.1, w.2.2⟩, decide (w.2.1 ≠ []))

/-- The position a path's directions name, bottom bit first. -/
def posW : List (List UInt8 × List UInt8 × Nat) → Nat
  | [] => 0
  | w :: ws => (if w.2.1 = [] then 0 else 1) + 2 * posW ws

/-- The position is below `2 ^ d` for `d` levels. -/
theorem posW_lt (ws : List (List UInt8 × List UInt8 × Nat)) : posW ws < 2 ^ ws.length := by
  induction ws with
  | nil => simp [posW]
  | cons w ws ih => simp only [posW, List.length_cons, pow_succ]; split_ifs <;> omega

/-- The bits of the witness's position are its directions. -/
theorem pathOf_bits_posW (t : Nat → Option Leaf) (ws : List (List UInt8 × List UInt8 × Nat)) :
    (pathOf t (posW ws) ws.length).map (·.2) = (wpath ws).map (·.2) := by
  simp only [pathOf, wpath, List.map_map]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons]
    congr 1
    · simp only [Function.comp, bitAt, idxAt, posW, pow_zero, Nat.div_one]
      split_ifs with h <;> simp [h]
    · rw [← ih]
      apply List.map_congr_left
      intro h _
      have hi : idxAt (posW (w :: ws)) (h + 1) = idxAt (posW ws) h := by
        simp only [idxAt, pow_succ', ← Nat.div_div_eq_div_mul, posW]
        congr 1
        split_ifs <;> omega
      simp only [Function.comp, bitAt, hi]

/-- For sums below `2 ^ 31` along the path, the script's accumulators are
the folds of the start nodes along the witness's path. -/
theorem levelsAcc_eq (ws : List (List UInt8 × List UInt8 × Nat)) :
    ∀ {a b : Nat} (nh oh : List UInt8), LevelsOK a b ws →
      levelsAcc nodePrefix a nh b oh ws =
        ((foldPath ⟨nh, a⟩ (wpath ws)).sum, (foldPath ⟨nh, a⟩ (wpath ws)).hash,
          (foldPath ⟨oh, b⟩ (wpath ws)).sum, (foldPath ⟨oh, b⟩ (wpath ws)).hash) := by
  induction ws with
  | nil => intros; rfl
  | cons w ws ih =>
    intro a b nh oh h
    obtain ⟨hc, ha, hb, -, h⟩ := h
    simp only [levelsAcc, wpath, List.map_cons, foldPath_cons]
    rw [ih _ _ h]
    have e : ∀ (x : List UInt8) (k : Nat), k < 2 ^ 31 →
        (⟨levelHash nodePrefix w.2.1 (x ++ enc9 (ScriptNum.encode (k : Int)))
          (w.1 ++ enc9 (ScriptNum.encode (w.2.2 : Int))), k + w.2.2⟩ : Node) =
          up (decide (w.2.1 ≠ [])) ⟨x, k⟩ ⟨w.1, w.2.2⟩ := by
      intro x k hk
      have := levelHash_up w.2.1 ⟨x, k⟩ ⟨w.1, w.2.2⟩
      simp only at this
      rw [enc9_encode hk, enc9_encode hc, this]
      cases hb' : decide (w.2.1 ≠ []) <;> simp [up, Node.parent, Nat.add_comm]
    rw [e nh a ha, e oh b hb]
    rfl

/-- Equal folds along the same bits, from 32-byte start hashes, with 32-byte
sibling hashes on the right: equal start hashes and sum encodings and
equal siblings, or a node collision. -/
theorem path_matchD :
    ∀ (P P' : List (Node × Bool)) {n n' : Node}, P.map (·.2) = P'.map (·.2) →
      n.hash.length = 32 → n'.hash.length = 32 → (∀ x ∈ P', x.1.hash.length = 32) →
      (foldPath n P).hash = (foldPath n' P').hash →
      NodeCollision ∨ (n.hash = n'.hash ∧
        List.Forall₂ (fun x y => x.1.hash = y.1.hash ∧ Node.enc64 x.1.sum = Node.enc64 y.1.sum)
          P P')
  | [], [], n, n', _, _, _, _, h => by
    exact .inr ⟨by simpa [foldPath] using h, .nil⟩
  | [], _ :: _, _, _, hb, _, _, _, _ => by simp at hb
  | _ :: _, [], _, _, hb, _, _, _, _ => by simp at hb
  | x :: P, y :: P', n, n', hb, hn, hn', hs, h => by
    simp only [List.map_cons, List.cons.injEq] at hb
    obtain ⟨hxy, hb⟩ := hb
    rw [foldPath_cons, foldPath_cons, hxy] at h
    rcases path_matchD P P' hb (up_hash_length _ _ _) (up_hash_length _ _ _)
      (fun z hz => hs z (by simp [hz])) h with hc | ⟨h1, hf⟩
    · exact .inl hc
    rcases up_hash_inj hn hn' (hs y (by simp)) h1 with hc | ⟨g1, -, g3, g4⟩
    · exact .inl hc
    exact .inr ⟨g1, .cons ⟨g3, g4⟩ hf⟩

/-- Nodes that agree in hash and in sum modulo `2 ^ 64`. -/
def NodeEqv (n n' : Node) : Prop := n.hash = n'.hash ∧ UInt64.ofNat n.sum = UInt64.ofNat n'.sum

/-- Folds along the same bits respect agreement of the start node and of
the siblings. -/
theorem foldPath_eqv :
    ∀ (P P' : List (Node × Bool)) {n n' : Node}, NodeEqv n n' →
      List.Forall₂ (fun x y => NodeEqv x.1 y.1 ∧ x.2 = y.2) P P' →
      NodeEqv (foldPath n P) (foldPath n' P')
  | [], [], _, _, h, _ => h
  | x :: P, y :: P', n, n', h, .cons ⟨hxy, hb⟩ hr => by
    rw [foldPath_cons, foldPath_cons, hb]
    apply foldPath_eqv P P' _ hr
    refine ⟨up_hash_congr _ h.1 (enc64_eq_iff.mpr h.2) hxy.1 (enc64_eq_iff.mpr hxy.2), ?_⟩
    simp only [up_sum, UInt64.ofNat_add, h.2, hxy.2]

/-- A subtree's hash has 32 bytes. -/
theorem nodeAt_hash_length (t : Nat → Option Leaf) (h i : Nat) :
    (nodeAt t h i).hash.length = 32 := by
  cases h
  · exact ofSlot_hash_length _
  · simp [nodeAt, Node.parent, Sha256.sha256_length]

/-- Sums along a path whose totals are below `2 ^ 31`, with minimal
directions, pass `LevelsOK`. -/
theorem levelsOK_of_bound :
    ∀ (ws : List (List UInt8 × List UInt8 × Nat)) {a b : Nat},
      a + sumC ws < 2 ^ 31 → b + sumC ws < 2 ^ 31 →
      (∀ w ∈ ws, w.2.1 = [] ∨ w.2.1 = [1]) → LevelsOK a b ws
  | [], _, _, _, _, _ => trivial
  | w :: ws, a, b, ha, hb, hd => by
    simp only [sumC, List.map_cons, List.sum_cons] at ha hb
    refine ⟨by omega, by omega, by omega, hd w (by simp), levelsOK_of_bound ws ?_ ?_
      (fun x hx => hd x (by simp [hx]))⟩
    · simp only [sumC]; omega
    · simp only [sumC]; omega

/-- A path's witness items have at most 32 bytes, given sums below `2 ^ 31`,
sibling hashes of at most 32 bytes and directions of at most one byte. -/
theorem levelsWitness_item_le :
    ∀ (ws : List (List UInt8 × List UInt8 × Nat)) {a b : Nat}, LevelsOK a b ws →
      (∀ w ∈ ws, w.1.length ≤ 32 ∧ w.2.1.length ≤ 1) →
      ∀ x ∈ levelsWitness a b ws, x.length ≤ 32
  | [], _, _, _, _ => by simp [levelsWitness]
  | w :: ws, a, b, ⟨hc, ha, hb, _, hok⟩, hw => by
    intro x hx
    simp only [levelsWitness, List.mem_append] at hx
    rcases hx with hx | hx
    · have e1 := encode_length_le_four hc
      have e2 := encode_length_le_four ha
      have e3 := encode_length_le_four hb
      obtain ⟨hw1, hw2⟩ := hw w (by simp)
      simp only [levelWitness, padItems, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [List.length_replicate]) <;> omega
    · exact levelsWitness_item_le ws hok (fun z hz => hw z (by simp [hz])) x hx

/-- Siblings that agree in hash and sum encoding, along equal bits, agree
as `NodeEqv` with equal sides. -/
theorem forall₂_eqv :
    ∀ (P P' : List (Node × Bool)),
      List.Forall₂ (fun x y => x.1.hash = y.1.hash ∧ Node.enc64 x.1.sum = Node.enc64 y.1.sum)
        P P' → P.map (·.2) = P'.map (·.2) →
      List.Forall₂ (fun x y => NodeEqv x.1 y.1 ∧ x.2 = y.2) P P'
  | [], [], _, _ => .nil
  | x :: P, y :: P', .cons ⟨h1, h2⟩ hr, hb => by
    simp only [List.map_cons, List.cons.injEq] at hb
    exact .cons ⟨⟨h1, enc64_inj h2⟩, hb.1⟩ (forall₂_eqv P P' hr hb.2)

end LeanScript.Layertree
