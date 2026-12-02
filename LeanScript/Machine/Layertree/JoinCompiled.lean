import LeanScript.Machine.Layertree.ExitCompiledD
import LeanScript.Machine.Layertree.JoinLeaf

/-!
  # layertree's `JOIN_0` on the depth-`d` tree model

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  A join at position `p` with node `n` replaces a position whose node hash
  is the empty leaf's by the opaque node `n` (`joinNext`), guarded by the
  operator key's signature (`JoinGuard`). The script sees the new node only
  by its hash and sum, so the joined position is opaque (`Slot.node`).

  `join_refinesD`: an accepted `JOIN_0` spend of a coin encoding
  well-formed tree `t` under any Merkle root `mr` is the join at the
  position the witness's directions name, with the witness's node, whose
  next tree output 0 encodes, or a collision of `x ↦ ccvSpk x mr` or of the
  node hash (`JoinCollisionD`). `join_complete_machineD`: a realised join
  into an empty position, authorised by the operator's signature and with
  a new total below `2 ^ 31`, has a witness the leaf accepts with
  `joinLogD`.

  Checked claims:
  * `join_refinesD`, `join_complete_machineD`, `join_conservationD`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

variable {d : Nat}

/-- A coin encodes a well-formed depth-`d` tree under Merkle root `mr`: its
scriptPubKey is the root hash's `ccvSpk` and its value the tree's total. -/
def TreeEncodes (d : Nat) (mr : List UInt8) (o : TxOut) (s : {t : Nat → Slot // WellFormedD d t}) :
    Prop :=
  ccvSpk (rootD d s.1).hash mr = some o.scriptPubKey.code.val ∧
    o.value = UInt64.ofNat (totalD d s.1)

/-- The join's guard: the operator key signed, the position's node hash is
the empty leaf's, and the new node has a 32-byte hash and a sum below
`2 ^ 31`. -/
def JoinGuard (key : List UInt8) (t : {t : Nat → Slot // WellFormedD d t})
    (a : Fin (2 ^ d) × Node) (offer : Offer) : Prop :=
  offer.signed key ∧ (t.1 a.1).toNode.hash = Node.empty.hash ∧ a.2.hash.length = 32 ∧
    a.2.sum < 2 ^ 31

/-- The join's next state: the tree with the position replaced by the
opaque node, unless its root hash is the empty tree's. -/
def joinNext (d : Nat) (t : {t : Nat → Slot // WellFormedD d t}) (a : Fin (2 ^ d) × Node) :
    Option {t : Nat → Slot // WellFormedD d t} :=
  if h : a.2.hash.length = 32 then
    nextTree d ⟨setD t.1 a.1 (.node a.2), wellFormedD_set t.2 a.1.2 h⟩
  else none

/-- **Value conservation of a join.** Joining node `n` at an empty position
adds exactly its sum to the tree's total. -/
theorem join_conservationD (t : Nat → Slot) {p : Nat} (hp : p < 2 ^ d) (hs : t p = .empty)
    (n : Node) : totalD d (setD t p (.node n)) = totalD d t + n.sum := by
  have := totalD_set t hp (.node n)
  simp only [hs, Slot.toNode, Node.empty, add_zero] at this
  exact this

/-- The named events under which an accepted `JOIN_0` spend of tree `t`
under Merkle root `mr` need not be its transition. -/
def JoinCollisionD (mr : List UInt8) (d : Nat) (t : Nat → Slot) : Prop :=
  (∃ r, Collision (fun x => ccvSpk x mr) r (rootD d t).hash) ∨ NodeCollision

/-- The log of a join of node `n` at position `p`. -/
def joinLogD (d : Nat) (t : Nat → Slot) (a : Fin (2 ^ d) × Node) (ctx : SpendContext) :
    List CcvEvent :=
  if (rootD d (setD t a.1 (.node a.2))).hash = (Node.emptyAt d).hash then
    [⟨.checkInput, ctx.index, 0⟩]
  else [⟨.checkInput, ctx.index, 0⟩, ⟨.default, 0, ctx.amount⟩]

/-- The stack items of a join of node `n` at position `p`. -/
def joinStackD (d : Nat) (t : Nat → Slot) (p : Nat) (n : Node) (sig : List UInt8) :
    List (List UInt8) :=
  let W := pathWitness t p d
  let os := ScriptNum.encode ((0 + sumC W : Nat) : Int)
  let ns := ScriptNum.encode ((n.sum + sumC W : Nat) : Int)
  [sig, ScriptNum.encode (n.sum : Int), n.hash] ++ levelsWitness n.sum 0 W ++
    [List.replicate os.length 0, List.replicate (4 - os.length) 0, List.replicate ns.length 0,
      List.replicate (4 - ns.length) 0]

/-- The witness of a join: the operator's signature on the leaf's
signature hash and the stack items. -/
def joinWitnessD (d : Nat) (key : List UInt8) (t : Nat → Slot) (a : Fin (2 ^ d) × Node)
    (ctx : SpendContext) (signer : Signer) : Option (List (List UInt8)) :=
  ((leafSighash ctx (joinScriptD d 0 key)).bind fun h => signer key h.bytes).map
    fun sig => joinStackD d t a.1 a.2 sig

/-- When a join's witness is accepted: the position is empty, the new node
has a 32-byte hash, the joined tree's total is below `2 ^ 31`, and the
oracle signs the leaf's signature hash with a verifying 64-byte signature
by the operator key. -/
def JoinAuthorisedD (d : Nat) (key : List UInt8) (t : Nat → Slot) (a : Fin (2 ^ d) × Node)
    (ctx : SpendContext) (signer : Signer) : Prop :=
  t a.1 = .empty ∧ a.2.hash.length = 32 ∧ totalD d (setD t a.1 (.node a.2)) < 2 ^ 31 ∧
    ∃ h sig, leafSighash ctx (joinScriptD d 0 key) = some h ∧ signer key h.bytes = some sig ∧
      sig.length = 64 ∧ Secp256k1.Schnorr.verify key h.bytes sig = true

set_option maxHeartbeats 4000000 in
-- The proof follows the leaf's meaning through the tree.
/-- **Refinement of `JOIN_0`.** For a 32-byte operator key, an accepted
spend, under any Merkle root `mr`, of a coin encoding well-formed depth-`d`
tree `t` is the join, guarded by the operator's signature, at the position
the witness's directions name with the witness's node, whose next tree
output 0 encodes; or a collision of `JoinCollisionD`. -/
theorem join_refinesD {mr key : List UInt8} (hk : key.length = 32) {t : Nat → Slot}
    (hwf : WellFormedD d t) {flags : Flags} {ctx : SpendContext} {annex : Option (List UInt8)}
    {w : Int} {ik : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent} {coin : TxOut}
    (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (hspkC : ccvSpk (rootD d t).hash mr = some coin.scriptPubKey.code.val)
    (hacc : JoinAcceptsD d 0 key flags ctx annex w ik mr stack log) :
    (∃ a, JoinGuard key ⟨t, hwf⟩ a (spendOffer (joinScriptD d 0 key) ctx annex stack) ∧
      ∀ s', joinNext d ⟨t, hwf⟩ a = some s' →
        ∃ o, ctx.tx.body.outputs.val[0]? = some o ∧ TreeEncodes d mr o s') ∨
    JoinCollisionD mr d t := by
  obtain ⟨sig, nh, ws, ow, oz, nw, nz, m, coin', rfl, hlen, -, hsig, hm, hnh, hok, -, -,
    hcoin', hspk, hfin⟩ := hacc
  change ctx.spentOutputs[ctx.index]? = some coin' at hcoin'
  rw [hcoin] at hcoin'
  cases hcoin'
  rw [Nat.sub_zero] at hlen
  subst hlen
  rw [levelsAcc_eq ws _ _ hok] at hspk hfin
  rw [show (⟨(Node.emptyAt 0).hash, 0⟩ : Node) = Node.empty from rfl] at hspk hfin
  have hp := posW_lt ws
  by_cases hr : (foldPath Node.empty (wpath ws)).hash = (rootD ws.length t).hash
  swap
  · exact .inr (.inl ⟨_, hr, hspk.trans hspkC.symm⟩)
  rw [rootD_path t hp] at hr
  rcases path_matchD _ _ (pathOf_bits_posW t ws).symm (by simp [Node.empty])
    (Slot.toNode_hash_length (hwf.1 _)) (fun x hx => by
      simp only [pathOf, List.mem_map] at hx
      obtain ⟨h, -, rfl⟩ := hx
      exact nodeAt_hash_length hwf.1 _ _) hr with hc | ⟨g1, hF⟩
  · exact .inr (.inr hc)
  have hnew : NodeEqv (foldPath ⟨nh, m⟩ (wpath ws))
      (rootD ws.length (setD t (posW ws) (.node ⟨nh, m⟩))) := by
    rw [rootD_set_path t hp]
    exact foldPath_eqv _ _ ⟨rfl, rfl⟩ (forall₂_eqv _ _ hF (pathOf_bits_posW t ws).symm)
  obtain ⟨hsne, -, -, hsch⟩ := hsig
  refine .inl ⟨(⟨posW ws, hp⟩, ⟨nh, m⟩),
    ⟨⟨sig, by simp, hsne, Env.tapscript_sigOk_eq_true.mpr (hsch hk)⟩, g1.symm, hnh, hm⟩, ?_⟩
  intro s' hs'
  simp only [joinNext, hnh, ↓reduceDIte, nextTree] at hs'
  split_ifs at hs' with hemp
  cases hs'
  rcases hfin with ⟨hE, -⟩ | ⟨-, ⟨hl4, -, -⟩, out0, hout, hspk0, hamt0, -⟩
  · exact absurd (hnew.1.symm.trans hE) hemp
  · refine ⟨out0, hout, ?_, ?_⟩
    · change ccvSpk (rootD _ (setD t (posW ws) (.node ⟨nh, m⟩))).hash _ = _
      rw [← hnew.1]; exact hspk0
    change out0.value = UInt64.ofNat (rootD _ (setD t (posW ws) (.node ⟨nh, m⟩))).sum
    apply le64_injective
    rw [← hamt0, pad4_encode_le64 (lt_of_encode_length hl4), hnew.2]

set_option maxHeartbeats 8000000 in
-- The witness's items and checks are produced one by one.
/-- **Completeness of `JOIN_0`.** For a 32-byte operator key, a join into
an empty position of a well-formed depth-`d` tree `t` encoded by the spent
coin, whose next tree output 0 encodes and which is authorised
(`JoinAuthorisedD`), has a witness: the builder's stack, which the leaf
accepts with `joinLogD` under any weight covering it, its sibling hashes
having 32 bytes. -/
theorem join_complete_machineD {mr key : List UInt8} (hk : key.length = 32) {t : Nat → Slot}
    (hwf : WellFormedD d t) {a : Fin (2 ^ d) × Node} {flags : Flags} {ctx : SpendContext}
    {signer : Signer} {ik : List UInt8} {coin : TxOut}
    (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (henc : TreeEncodes d mr coin ⟨t, hwf⟩)
    (hnext : ∀ s', joinNext d ⟨t, hwf⟩ a = some s' →
      ∃ o, ctx.tx.body.outputs.val[0]? = some o ∧ TreeEncodes d mr o s')
    (hauth : JoinAuthorisedD d key t a ctx signer) :
    ∃ stack, joinWitnessD d key t a ctx signer = some stack ∧
      ∀ weight : Int, (weightOf stack : Int) ≤ weight →
        JoinSideD (d - 0) stack ∧
          JoinAcceptsD d 0 key flags ctx none weight ik mr stack (joinLogD d t a ctx) := by
  obtain ⟨⟨p, hp⟩, n⟩ := a
  obtain ⟨hslot, hnl, htot, h, sig, hh, hsig, hlen, hver⟩ := hauth
  simp only at hslot hnl htot hh hsig hver
  set m := n.sum with hmdef
  set W := pathWitness t p d with hWdef
  have hwp : wpath W = pathOf t p d := wpath_pathWitness t p d
  have hlenW : W.length = d := by simp [hWdef, pathWitness, pathOf]
  have hsumW : sumC W = ((pathOf t p d).map fun x => x.1.sum).sum := by
    simp [hWdef, sumC, pathWitness, List.map_map, Function.comp_def]
  have htp : totalD d t = 0 + sumC W := by
    rw [totalD, rootD_path t hp, foldPath_sum, hslot, hsumW]; rfl
  have htn : totalD d (setD t p (.node n)) = m + sumC W := by
    rw [totalD, rootD_set_path t hp, foldPath_sum, hsumW]; rfl
  have hm : m < 2 ^ 31 := by omega
  have hokW : LevelsOK m 0 W := levelsOK_of_bound W (by omega) (by omega) (by
    intro w hw
    simp only [hWdef, pathWitness, List.mem_map] at hw
    obtain ⟨x, -, rfl⟩ := hw
    exact dirItem_sel _)
  have hacc := levelsAcc_eq W n.hash (Node.emptyAt 0).hash hokW
  rw [hwp, show (⟨n.hash, m⟩ : Node) = (Slot.node n).toNode from rfl, ← rootD_set_path t hp,
    show (⟨(Node.emptyAt 0).hash, 0⟩ : Node) = (t p).toNode by rw [hslot]; rfl,
    ← rootD_path t hp] at hacc
  obtain ⟨hspkC, hval⟩ := henc
  refine ⟨joinStackD d t p n sig, by simp [joinWitnessD, hh, hsig], fun weight hw => ?_⟩
  have hsiglen : (64 : Int) ≤ weight := by
    have : sig.length ≤ weightOf (joinStackD d t p n sig) := by
      simp [weightOf, joinStackD]
    omega
  have hsne : sig ≠ [] := by rintro rfl; simp at hlen
  have hchk : (ctx.signatureChecker none
      (some (tapleafHash tapscriptLeafVersion (joinScriptD d 0 key)))).checkSchnorr sig key
        0xFFFFFFFF = .ok () := Env.tapscript_sigOk_eq_true.mp (sigOk_of_signer hh hlen hver)
  have hWsh : ∀ w ∈ W, w.1.length = 32 ∧ w.2.1.length ≤ 1 := by
    intro w hw
    simp only [hWdef, pathWitness, pathOf, List.mem_map] at hw
    obtain ⟨x, ⟨h, -, rfl⟩, rfl⟩ := hw
    exact ⟨nodeAt_hash_length hwf.1 _ _, by cases bitAt p h <;> simp [dirItem]⟩
  refine ⟨fun i hi x hx => ?_, ?_⟩
  · rw [Nat.sub_zero, ← hlenW] at hi
    rw [joinStackD, show 6 + 9 * i = 3 + (9 * i + 3) by omega, List.append_assoc,
      List.getElem?_append_right (by simp), List.getElem?_append_left
        (by simp only [List.length_cons, List.length_nil]
            rw [levelsWitness_length, ← hWdef]; omega)] at hx
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left] at hx
    rw [levelsWitness_getElem W m 0 i hi] at hx
    cases hx
    exact (hWsh _ (List.getElem_mem hi)).1
  refine ⟨sig, n.hash, W, _, _, _, _, m, coin, rfl, by rw [hlenW, Nat.sub_zero], ?_, ?_, hm,
    hnl, hokW, ?_, ?_, hcoin, ?_, ?_⟩
  · -- item sizes
    have e2 := encode_length_le_four hm
    have e7 := encode_length_le_four (a := 0 + sumC W) (by omega)
    have e8 := encode_length_le_four (a := m + sumC W) (by omega)
    have hlw := levelsWitness_item_le W hokW (fun w hw => ⟨(hWsh w hw).1.le, (hWsh w hw).2⟩)
    intro x hx
    rw [joinStackD] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (try simp only [hlen, hnl, ← hmdef]) <;> omega
      · have := hlw _ hx; omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [List.length_replicate, ← hmdef, ← hWdef] <;>
        omega
  · exact ⟨hsne, by omega, by intro h; rw [h] at hk; simp at hk, fun _ => hchk⟩
  · simp only [hacc]
    rw [show (rootD d t).sum = 0 + sumC W from htp]
    exact padOf_encode (by omega)
  · simp only [hacc]
    rw [TxView.ofSpend_amount]
    simp only [SpendContext.amount, hcoin, Option.map_some, Option.getD_some, hval]
    rw [show (rootD d t).sum = 0 + sumC W from htp, pad4_encode_le64 (by omega), htp]
  · simp only [hacc]
    exact hspkC
  · simp only [hacc, joinLogD]
    by_cases hE : (rootD d (setD t p (.node n))).hash = (Node.emptyAt d).hash
    · simp only [hE, ↓reduceIte]
      refine .inl ⟨trivial, ?_⟩
      simp [TxView.ofSpend]
    · simp only [hE, ↓reduceIte]
      obtain ⟨out0, hout, hspk0, hval0⟩ := hnext ⟨setD t p (.node n), wellFormedD_set hwf hp hnl⟩
        (by simp [joinNext, hnl, nextTree, hE])
      refine .inr ⟨hE, ?_, out0, hout, hspk0, ?_, ?_⟩
      · rw [show (rootD d (setD t p (.node n))).sum = m + sumC W from htn]
        exact padOf_encode (by omega)
      · rw [hval0, show (rootD d (setD t p (.node n))).sum = m + sumC W from htn, htn,
          pad4_encode_le64 (by omega)]
      · simp [TxView.ofSpend, SpendContext.amount, TxView.amount]

end LeanScript.Layertree
