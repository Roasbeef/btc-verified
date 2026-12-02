import LeanScript.Machine.Layertree.BridgeD
import LeanScript.Machine.Layertree.ExitCompiled

/-!
  # layertree's `EXIT_1` at depth `d`, compiled

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `exitCompiledD d hd` realises `exitMachineD d` (the dense depth-`d` tree
  with taptree `{EXIT_1}`, `d ≤ 100`; the obligations' lemmas hold under any
  Merkle root, for use in larger taptrees) with the leaf `exitLeafD d hd`. The
  obligations are the depth-2 ones with the path of `d` levels:
  `exit_refinesD` (an accepted spend is the transition at the position the
  witness's directions name, or one of the named events of
  `ExitCollisionD`, which include an opaque position opened as a leaf)
  and `exit_complete_machineD` (a realised, authorised transition has a
  witness the leaf accepts with `exitLogD`).
  `exit_lineageD` is the chain-level corollary.

  Checked claims:
  * `exit_refinesD`, `exit_complete_machineD`, `exitCompiledD`,
    `exit_refinementD`, `exit_lineageD`.
  * `exitScriptD_two`: at depth 2 the script is `exitScript2`, so
    `exitCompiledD 2` is the depth-2 instance over position functions
    (`rootD_two_ofOption` relates its roots to `root2`).
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

variable {d : Nat}

/-- The depth-`d` taptree's Merkle root. -/
def exitRootD (d : Nat) (hd : d ≤ 100) : List UInt8 := exitTree.root fun _ => (exitLeafD d hd).key

/-- Some opaque position of `t` has a hash that is the leaf-tag hash of a
message: a witness can open it as a leaf. This is not a hash collision:
it is how a leaf joined as an opaque node (`JOIN_0`) is exited, which the
tree model does not grant. -/
def OpaqueLeafHash (t : Nat → Slot) : Prop :=
  ∃ q n x, t q = .node n ∧ Sha256.sha256 (leafPrefix ++ x) = n.hash

/-- The named events under which an accepted spend of depth-`d` tree `t`
under Merkle root `mr` need not be its transition: a collision of
`x ↦ ccvSpk x mr` at the witness's old root and `t`'s, a node or leaf hash
collision, a leaf record hashing to the empty leaf, or an opaque position
opened as a leaf (`OpaqueLeafHash`). -/
def ExitCollisionD (mr : List UInt8) (d : Nat) (t : Nat → Slot) : Prop :=
  (∃ r, Collision (fun x => ccvSpk x mr) r (rootD d t).hash) ∨ NodeCollision ∨
    LeafCollision ∨ EmptyLeafHash ∨ OpaqueLeafHash t

/-- The log of an exit of the leaf at position `p` of a depth-`d` tree. -/
def exitLogD (d : Nat) (t : Nat → Slot) (p : Nat) (ctx : SpendContext) : List CcvEvent :=
  match t p with
  | .leaf l =>
    if (rootD d (removeD t p)).hash = (Node.emptyAt d).hash then
      [⟨.deduct, 1, l.amount⟩, ⟨.checkInput, ctx.index, 0⟩]
    else
      [⟨.deduct, 1, l.amount⟩, ⟨.checkInput, ctx.index, 0⟩,
        ⟨.default, 0, ctx.amount - l.amount⟩]
  | _ => []

/-- Position `p`'s path as level witnesses. -/
def pathWitness (t : Nat → Slot) (p d : Nat) : List (List UInt8 × List UInt8 × Nat) :=
  (pathOf t p d).map fun x => (x.1.hash, dirItem x.2, x.1.sum)

/-- The stack items of an exit of leaf `l` at position `p` of a depth-`d`
tree. -/
def exitStackD (d : Nat) (t : Nat → Slot) (p : Nat) (evict : Bool) (l : Leaf)
    (sig : List UInt8) : List (List UInt8) :=
  let m := l.amount.toNat
  let W := pathWitness t p d
  let ean := ScriptNum.encode (l.evictAfter.toNat : Int)
  let an := ScriptNum.encode (m : Int)
  let os := ScriptNum.encode ((m + sumC W : Nat) : Int)
  let ns := ScriptNum.encode ((0 + sumC W : Nat) : Int)
  [dirItem evict, sig, List.replicate ean.length 0, List.replicate (4 - ean.length) 0, ean,
    List.replicate an.length 0, List.replicate (4 - an.length) 0, an, le32 l.seq, le32 l.nonce,
    le32 l.evictAfter, l.evictorKey, l.ownerKey, l.exitKey, Ext.le64 l.amount] ++
    levelsWitness 0 m W ++
    [List.replicate os.length 0, List.replicate (4 - os.length) 0, List.replicate ns.length 0,
      List.replicate (4 - ns.length) 0]

/-- The witness of an exit at depth `d`. -/
def exitWitnessD (d : Nat) (t : Nat → Slot) (a : Fin (2 ^ d) × Bool)
    (ctx : SpendContext) (signer : Signer) : Option (List (List UInt8)) :=
  match t a.1 with
  | .leaf l =>
    ((leafSighash ctx (exitScriptD d)).bind fun h => signer (exitKey l a.2) h.bytes).map
      fun sig => exitStackD d t a.1 a.2 l sig
  | _ => none

/-- When an exit's witness is accepted at depth `d`: as at depth 2. -/
def ExitAuthorisedD (d : Nat) (t : Nat → Slot) (a : Fin (2 ^ d) × Bool)
    (ctx : SpendContext) (signer : Signer) : Prop :=
  ∃ l, t a.1 = .leaf l ∧ totalD d t < 2 ^ 31 ∧ l.evictAfter.toNat < 2 ^ 31 ∧
    (∃ h sig, leafSighash ctx (exitScriptD d) = some h ∧
      signer (exitKey l a.2) h.bytes = some sig ∧ sig.length = 64 ∧
      Secp256k1.Schnorr.verify (exitKey l a.2) h.bytes sig = true) ∧
    (a.2 = true → (leafEnv ctx (exitScriptD d)).lockTimeOk (l.evictAfter.toNat : Int) = true)

/-- A witness path's sides are its directions' and its siblings its
nodes'. -/
theorem wpath_pathWitness (t : Nat → Slot) (p d : Nat) :
    wpath (pathWitness t p d) = pathOf t p d := by
  simp only [wpath, pathWitness, List.map_map]
  conv_rhs => rw [← List.map_id (pathOf t p d)]
  apply List.map_congr_left
  intro x _
  obtain ⟨n, b⟩ := x
  cases b <;> rfl

/-- The emptied tree's root, from the witness's agreeing path. -/
theorem newRoot_eqvD {t : Nat → Slot} {ws : List (List UInt8 × List UInt8 × Nat)}
    (hF : List.Forall₂ (fun x y => x.1.hash = y.1.hash ∧ Node.enc64 x.1.sum = Node.enc64 y.1.sum)
      (wpath ws) (pathOf t (posW ws) ws.length)) :
    NodeEqv (foldPath Node.empty (wpath ws)) (rootD ws.length (removeD t (posW ws))) := by
  rw [rootD_remove_path t (posW_lt ws)]
  exact foldPath_eqv _ _ ⟨rfl, rfl⟩ (forall₂_eqv _ _ hF (pathOf_bits_posW t ws).symm)

set_option maxHeartbeats 4000000 in
-- The proof follows the leaf's meaning through the tree, case by case.
/-- **Refinement of the depth-`d` `EXIT_1` leaf.** An accepted spend, under
any Merkle root `mr`, of a coin encoding well-formed depth-`d` tree `t`
(BIP65 active) is `exitMachineD d`'s transition at the position the
witness's directions name, evicting exactly when the witness's selector is
`[0x01]`, or one of the named events of `ExitCollisionD`. -/
theorem exit_refinesD {mr : List UInt8} {t : Nat → Slot} (hwf : WellFormedD d t)
    {flags : Flags} {ctx : SpendContext} {annex : Option (List UInt8)} {w : Int}
    {ik : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent} {coin : TxOut}
    (hpre : flags.checkLockTimeVerify = true)
    (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (hspkC : ccvSpk (rootD d t).hash mr = some coin.scriptPubKey.code.val)
    (hacc : ExitAcceptsD d flags ctx annex w ik mr stack log) :
    (∃ a, (exitMachineD d).Guard () ⟨t, hwf⟩ a (spendOffer (exitScriptD d) ctx annex stack) ∧
      (exitMachineD d).Realises mr () ⟨t, hwf⟩ a ctx.tx.body.outputs.val) ∨
    ExitCollisionD mr d t := by
  obtain ⟨ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok, ek, a8, ws, ow, oz, nw, nz,
    m, o1, coin', rfl, rfl, -, hauth, ⟨ho1, ⟨naked, hn, hspk1⟩, -, ha8⟩, hf, rfl, hok, -, -,
    hcoin', hspk, hfin⟩ := hacc
  change ctx.spentOutputs[ctx.index]? = some coin' at hcoin'
  rw [hcoin] at hcoin'
  cases hcoin'
  obtain ⟨-, han, -, -, hpad8, hseq, hnon, hea, hevk, hok', hek⟩ := hf
  have ha8l : a8.length = 8 := by rw [← hpad8]; simp [pad4_length han]
  rw [levelsAcc_eq ws _ _ hok] at hspk hfin
  rw [show (⟨List.replicate 32 0, 0⟩ : Node) = Node.empty from rfl] at hfin
  have hp := posW_lt ws
  by_cases hr : (foldPath ⟨Sha256.sha256 (leafPrefix ++ joinRecord seq nonce ea evk ok ek a8), m⟩
      (wpath ws)).hash = (rootD ws.length t).hash
  swap
  · exact .inr (.inl ⟨_, hr, hspk.trans hspkC.symm⟩)
  rw [rootD_path t hp] at hr
  rcases path_matchD _ _ (pathOf_bits_posW t ws).symm (Sha256.sha256_length _)
    (Slot.toNode_hash_length (hwf.1 _)) (fun x hx => by
      simp only [pathOf, List.mem_map] at hx
      obtain ⟨h, -, rfl⟩ := hx
      exact nodeAt_hash_length hwf.1 _ _) hr with hc | ⟨g1, hF⟩
  · exact .inr (.inr (.inl hc))
  cases hslot : t (posW ws) with
  | empty =>
    rw [hslot] at g1
    exact .inr (.inr (.inr (.inr (.inl ⟨_, g1⟩))))
  | node n =>
    rw [hslot] at g1
    exact .inr (.inr (.inr (.inr (.inr ⟨_, n, _, hslot, g1⟩))))
  | leaf l =>
    rw [hslot] at g1
    by_cases hrec : joinRecord seq nonce ea evk ok ek a8 = l.serialize
    swap
    · exact .inr (.inr (.inr (.inl ⟨_, _, hrec, g1⟩)))
    have hwfl : l.WellFormed := by have := hwf.1 (posW ws); rwa [hslot] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      joinRecord_eq_serialize hwfl ha8l hek hok' hevk hea hrec
    have hnew := newRoot_eqvD hF
    have hnext : ∀ s', (exitMachineD ws.length).next () ⟨t, hwf⟩
        (⟨posW ws, hp⟩, decide (ie = [1])) = some s' →
        (∃ o, ctx.tx.body.outputs.val[0]? = some o ∧
          (exitMachineD ws.length).Encodes mr o s') ∨
          ExitCollisionD mr ws.length t := by
      intro s' hs'
      simp only [exitMachineD, nextTree] at hs'
      split_ifs at hs' with hemp
      cases hs'
      rcases hfin with ⟨hE, -⟩ | ⟨-, ⟨hl4, -, -⟩, out0, hout, hspk0, hamt0, -⟩
      · exact absurd (hnew.1.symm.trans hE) hemp
      · refine .inl ⟨out0, hout, ?_, ?_⟩
        · change ccvSpk (rootD _ (removeD t (posW ws))).hash _ = _
          rw [← hnew.1]; exact hspk0
        change out0.value = UInt64.ofNat (rootD _ (removeD t (posW ws))).sum
        apply le64_injective
        rw [← hamt0, pad4_encode_le64 (lt_of_encode_length hl4), hnew.2]
    have hnaked : naked = l.exitKey := by
      rw [ccvNakedKey_of_length hek] at hn; exact (Option.some.inj hn).symm
    subst hnaked
    have hpay : o1 = payout l.amount l.exitKey := eq_payout (le64_injective ha8) hspk1 hek
    subst hpay
    by_cases hcol : ExitCollisionD mr ws.length t
    · exact .inr hcol
    left
    refine ⟨(⟨posW ws, hp⟩, decide (ie = [1])), ⟨l, hslot, ?_⟩, ?_, ?_⟩
    · rcases hauth with ⟨rfl, hcltv, ⟨hsne, -, -, hsch⟩, hlen, -, -, hpad⟩ | ⟨rfl, hsne, -, -, hsch⟩
      · simp only [decide_true, ↓reduceIte]
        exact ⟨⟨sig, by simp, hsne, Env.tapscript_sigOk_eq_true.mpr (hsch hevk)⟩,
          lockTime_of_cltv hwfl hpre hcltv hlen hpad⟩
      · simp only [show ([] : List UInt8) ≠ [1] by simp, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨sig, by simp, hsne, Env.tapscript_sigOk_eq_true.mpr (hsch hok')⟩
    · intro s' hs'
      rcases hnext s' hs' with h | h
      · exact h
      · exact absurd h hcol
    · refine ⟨fun jo hjo => ?_, fun _ h => by cases h⟩
      simp only [exitMachineD, hslot, List.mem_singleton] at hjo
      subst hjo
      exact ho1

set_option maxHeartbeats 8000000 in
-- The witness's items and checks are produced one by one.
/-- **Completeness of the depth-`d` `EXIT_1` leaf.** For a well-formed
depth-`d` tree `t` encoded by the spent coin, a transition at
`(p, evict)` realised by the outputs and authorised (`ExitAuthorisedD`)
has a witness: the builder's stack, which the leaf accepts with `exitLogD`
under any weight covering it, its sibling hashes having 32 bytes. -/
theorem exit_complete_machineD {mr : List UInt8} {t : Nat → Slot} (hwf : WellFormedD d t)
    {a : Fin (2 ^ d) × Bool} {flags : Flags} {ctx : SpendContext} {signer : Signer}
    {ik : List UInt8} {coin : TxOut} (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (henc : (exitMachineD d).Encodes mr coin ⟨t, hwf⟩)
    (hreal : (exitMachineD d).Realises mr () ⟨t, hwf⟩ a ctx.tx.body.outputs.val)
    (hauth : ExitAuthorisedD d t a ctx signer) :
    ∃ stack, exitWitnessD d t a ctx signer = some stack ∧
      ∀ weight : Int, (weightOf stack : Int) ≤ weight →
        ExitSideD d stack ∧
          ExitAcceptsD d flags ctx none weight ik mr stack (exitLogD d t a.1 ctx) := by
  obtain ⟨⟨p, hp⟩, ev⟩ := a
  obtain ⟨l, hslot, htot, heaf, ⟨h, sig, hh, hsig, hlen, hver⟩, hlock⟩ := hauth
  simp only at hslot hlock hh hsig hver
  have hwfl : l.WellFormed := by have := hwf.1 p; rwa [hslot] at this
  obtain ⟨hek, hok, hevk, -⟩ := hwfl
  set m := l.amount.toNat with hmdef
  set W := pathWitness t p d with hWdef
  have hwp : wpath W = pathOf t p d := wpath_pathWitness t p d
  have hlenW : W.length = d := by simp [hWdef, pathWitness, pathOf]
  have hsumW : sumC W = ((pathOf t p d).map fun x => x.1.sum).sum := by
    simp [hWdef, sumC, pathWitness, List.map_map, Function.comp_def]
  have htp : totalD d t = m + sumC W := by
    rw [totalD, rootD_path t hp, foldPath_sum, hslot, hsumW]; rfl
  have htr : totalD d (removeD t p) = 0 + sumC W := by
    rw [totalD, rootD_remove_path t hp, foldPath_sum, hsumW]; rfl
  have hm : m < 2 ^ 31 := by omega
  have hokW : LevelsOK 0 m W := levelsOK_of_bound W (by omega) (by omega) (by
    intro w hw
    simp only [hWdef, pathWitness, List.mem_map] at hw
    obtain ⟨x, -, rfl⟩ := hw
    exact dirItem_sel _)
  have hleaf : (⟨Sha256.sha256 (leafPrefix ++ joinRecord (le32 l.seq) (le32 l.nonce)
      (le32 l.evictAfter) l.evictorKey l.ownerKey l.exitKey (Ext.le64 l.amount)), m⟩ : Node) =
      (t p).toNode := by
    rw [hslot]
    simp [Slot.toNode, Node.ofLeaf, joinRecord, Leaf.serialize, List.append_assoc, hmdef]
  have hacc := levelsAcc_eq W (List.replicate 32 0)
    (Sha256.sha256 (leafPrefix ++ joinRecord (le32 l.seq) (le32 l.nonce) (le32 l.evictAfter)
      l.evictorKey l.ownerKey l.exitKey (Ext.le64 l.amount))) hokW
  rw [hwp, hleaf, ← rootD_path t hp, show (⟨List.replicate 32 0, 0⟩ : Node) = Node.empty from rfl,
    ← rootD_remove_path t hp] at hacc
  obtain ⟨hspkC, hval⟩ := henc
  change ccvSpk (rootD d t).hash _ = _ at hspkC
  change coin.value = UInt64.ofNat (totalD d t) at hval
  obtain ⟨hnext, houts, -⟩ := hreal
  have ho1 : ctx.tx.body.outputs.val[1]? = some (payout l.amount l.exitKey) :=
    houts (1, payout l.amount l.exitKey) (by simp [exitMachineD, hslot])
  refine ⟨exitStackD d t p ev l sig, by simp [exitWitnessD, hslot, hh, hsig], fun weight hw => ?_⟩
  have hsiglen : (64 : Int) ≤ weight := by
    have : sig.length ≤ weightOf (exitStackD d t p ev l sig) := by
      simp [weightOf, exitStackD]; omega
    omega
  have hsne : sig ≠ [] := by rintro rfl; simp at hlen
  have hchk : (ctx.signatureChecker none
      (some (tapleafHash tapscriptLeafVersion (exitScriptD d)))).checkSchnorr sig (exitKey l ev)
        0xFFFFFFFF = .ok () := Env.tapscript_sigOk_eq_true.mp (sigOk_of_signer hh hlen hver)
  have hWsh : ∀ w ∈ W, w.1.length = 32 ∧ w.2.1.length ≤ 1 := by
    intro w hw
    simp only [hWdef, pathWitness, pathOf, List.mem_map] at hw
    obtain ⟨x, ⟨h, -, rfl⟩, rfl⟩ := hw
    exact ⟨nodeAt_hash_length hwf.1 _ _, by cases bitAt p h <;> simp [dirItem]⟩
  refine ⟨fun i hi x hx => ?_, ?_⟩
  · rw [← hlenW] at hi
    rw [exitStackD, show 18 + 9 * i = 15 + (9 * i + 3) by omega, List.append_assoc,
      List.getElem?_append_right (by simp), List.getElem?_append_left
        (by simp only [List.length_cons, List.length_nil]
            rw [levelsWitness_length, ← hWdef]; omega)] at hx
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left] at hx
    rw [levelsWitness_getElem W 0 m i hi] at hx
    cases hx
    exact (hWsh _ (List.getElem_mem hi)).1
  refine ⟨dirItem ev, sig, _, _, ScriptNum.encode (l.evictAfter.toNat : Int), _, _,
    ScriptNum.encode (m : Int), le32 l.seq, le32 l.nonce, le32 l.evictAfter, l.evictorKey,
    l.ownerKey, l.exitKey, Ext.le64 l.amount, W, _, _, _, _, m, payout l.amount l.exitKey, coin,
    rfl, hlenW, ?_, ?_, ?_, ?_, rfl, hokW, ?_, ?_, hcoin, ?_, ?_⟩
  · -- item sizes
    have e1 := encode_length_le_four heaf
    have e2 := encode_length_le_four hm
    have e7 := encode_length_le_four (a := m + sumC W) (by omega)
    have e8 := encode_length_le_four (a := 0 + sumC W) (by omega)
    have hl32 : ∀ x : UInt32, (le32 x).length = 4 := fun _ => by simp [le32]
    have hl64 : (Ext.le64 l.amount).length = 8 := by simp [Ext.le64]
    have hd0 : (dirItem ev).length ≤ 1 := by cases ev <;> simp [dirItem]
    have hlw := levelsWitness_item_le W hokW (fun w hw => ⟨(hWsh w hw).1.le, (hWsh w hw).2⟩)
    intro x hx
    rw [exitStackD] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
        (try simp only [List.length_replicate, hl32, hl64, hek, hok, hevk, hlen, ← hmdef]) <;>
          omega
      · have := hlw _ hx; omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [List.length_replicate, ← hmdef, ← hWdef] <;>
        omega
  · -- the authorisation
    cases ev
    · refine .inr ⟨rfl, hsne, by omega, by intro h; rw [h] at hok; simp at hok, fun _ => hchk⟩
    · refine .inl ⟨rfl, fun _ => ⟨_, ScriptNum.read_encode false
        ((encode_length_le_four heaf).trans (by norm_num)), by omega, hlock rfl⟩,
        ⟨hsne, by omega, by intro h; rw [h] at hevk; simp at hevk, fun _ => hchk⟩,
        encode_length_le_four heaf, rfl, rfl, pad4_encode_le32 heaf⟩
  · -- output 1
    refine ⟨ho1, ⟨l.exitKey, ccvNakedKey_of_length hek, by
      simp [payout, List.take_of_length_le, p2trScript, hek]⟩, ?_, rfl⟩
    change l.amount ≤ (TxView.ofSpend ctx ik mr).amount
    rw [TxView.ofSpend_amount]
    simp only [SpendContext.amount, hcoin, Option.map_some, Option.getD_some, hval]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · -- the leaf record
    refine ⟨⟨m, hm, rfl⟩, encode_length_le_four hm, rfl, rfl, ?_, by simp [le32],
      by simp [le32], by simp [le32], hevk, hok, hek⟩
    rw [pad4_encode_le64 hm, hmdef, UInt64.ofNat_toNat]
  · simp only [hacc]
    rw [show (rootD d t).sum = m + sumC W from htp]
    exact padOf_encode (by omega)
  · -- the old amount
    simp only [hacc]
    rw [TxView.ofSpend_amount]
    simp only [SpendContext.amount, hcoin, Option.map_some, Option.getD_some, hval]
    rw [show (rootD d t).sum = m + sumC W from htp, pad4_encode_le64 (by omega), htp]
  · -- the old root
    simp only [hacc]
    exact hspkC
  · -- the new root
    simp only [hacc, exitLogD, hslot]
    by_cases hE : (rootD d (removeD t p)).hash = (Node.emptyAt d).hash
    · simp only [hE, ↓reduceIte]
      refine .inl ⟨trivial, ?_⟩
      simp [deductEvent, payout, TxView.ofSpend]
    · simp only [hE, ↓reduceIte]
      obtain ⟨out0, hout, hspk0, hval0⟩ := hnext ⟨removeD t p, wellFormedD_remove hwf p⟩
        (by simp [exitMachineD, nextTree, hE])
      change ccvSpk (rootD d (removeD t p)).hash _ = _ at hspk0
      change out0.value = UInt64.ofNat (totalD d (removeD t p)) at hval0
      refine .inr ⟨hE, ?_, out0, hout, hspk0, ?_, ?_⟩
      · rw [show (rootD d (removeD t p)).sum = 0 + sumC W from htr]
        exact padOf_encode (by omega)
      · rw [hval0, show (rootD d (removeD t p)).sum = 0 + sumC W from htr, htr,
          pad4_encode_le64 (by omega)]
      · simp [deductEvent, payout, TxView.ofSpend, SpendContext.amount, TxView.amount]

/-- **layertree's depth-`d` `EXIT_1`, compiled** (`d ≤ 100`). -/
def exitCompiledD (d : Nat) (hd : d ≤ 100) : Compiled ExtOpcodes.layertree (exitMachineD d) where
  leaf _ := exitLeafD d hd
  tree := exitTree
  depth_le := by simp [exitTree, TapTree.depth]
  Collision _ s _ _ := ExitCollisionD (exitRootD d hd) d s.1
  witness _ s a ctx signer := exitWitnessD d s.1 a ctx signer
  Authorised _ s a ctx signer := ExitAuthorisedD d s.1 a ctx signer
  log _ s a ctx := exitLogD d s.1 a.1 ctx
  refines := by
    intro _ _ s _ _ _ _ _ _ _ _ hpre hcoin henc _ hacc _
    exact exit_refinesD s.2 hpre hcoin henc.1 hacc
  complete := by
    intro _ _ s _ _ _ _ _ _ _ hcoin henc _ hreal hauth
    exact exit_complete_machineD s.2 hcoin henc hreal hauth

/-- **Refinement for `EXIT_1` at depth `d`.** `Compiled.refinement` for
`exitCompiledD d hd`. -/
theorem exit_refinementD (hd : d ≤ 100) {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
    {coins : List Coin} {tx : Tx} {i : Nat} {coin : Coin} {s : (exitMachineD d).State}
    (hlen : coins.length = tx.body.inputs.val.length) (hcoin : coins[i]? = some coin)
    (henc : (exitMachineD d).Encodes (exitCompiledD d hd).merkleRoot coin.output s)
    (hok : xTxCheck flags ExtOpcodes.layertree coins tx = true)
    (hkey : NoKeyPathSpend ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i)
      (coin.output.scriptPubKey.code.val.drop 2)) :
    (exitCompiledD d hd).Transition s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) ∨
      (exitCompiledD d hd).SpendCollision s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) :=
  (exitCompiledD d hd).refinement hwitness htaproot (fun _ _ => hcltv) hlen hcoin henc hok hkey

/-- **The chain-level corollary for `EXIT_1` at depth `d`.** Along any chain
of accepted spends from a coin encoding well-formed tree `t₀`, the last
coin encodes a tree reachable from `t₀` whose total is at most `t₀`'s, and
its value is that tree's total (as a 64-bit amount), or some step made a
terminal exit from a reachable tree or exhibits one of the named events. -/
theorem exit_lineageD (hd : d ≤ 100) {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
    {t₀ : (exitMachineD d).State} {steps : List SpendStep} {c c' : TxOut}
    (henc : (exitMachineD d).Encodes (exitCompiledD d hd).merkleRoot c t₀)
    (hch : Chain ExtOpcodes.layertree flags c steps c') :
    (∃ t : (exitMachineD d).State, (exitMachineD d).Reachable t₀ t ∧
        totalD d t.1 ≤ totalD d t₀.1 ∧ c'.value = UInt64.ofNat (totalD d t.1) ∧
        (exitMachineD d).Encodes (exitCompiledD d hd).merkleRoot c' t) ∨
      (exitCompiledD d hd).Escape t₀ steps := by
  rcases (exitCompiledD d hd).lineage hwitness htaproot (fun _ _ => hcltv)
    Relation.ReflTransGen.refl henc hch with ⟨t, hr, he⟩ | h
  · exact .inl ⟨t, hr, reachable_totalD hr, he.2, he⟩
  · exact .inr h

/-- At depth 2 the general script is the depth-2 script. -/
theorem exitScriptD_two : exitScriptD 2 = exitScript2 := by
  rw [exitScriptD, exitScript2, emptyHash2_eq]

end LeanScript.Layertree
