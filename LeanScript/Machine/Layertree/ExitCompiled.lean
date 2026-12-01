import LeanScript.Machine.Layertree.Bridge
import LeanScript.Machine.Lineage
import LeanScript.Sign

/-!
  # layertree's depth-2 `EXIT_1`, compiled

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `exitCompiled` realises `exitMachine` (the dense depth-2 tree with
  taptree `{EXIT_1}`) on chain with the leaf `exitLeaf`, discharging both
  obligations of `Compiled`:

  * refinement (`exit_refines`): an accepted `EXIT_1` spend of a coin that
    encodes tree `t` removes the leaf at the position its directions name,
    authorised as the machine's guard says, pays the leaf's exact amount to
    `P2TR(exit_key)` at output 1 and (unless the tree is now empty) carries
    the emptied tree at output 0 — or one of the named events of
    `ExitCollision`: a collision of `d ↦ ccvSpk d m` at the witness's old
    root and the tree's root, a node-hash or leaf-hash collision, or a leaf
    record hashing to the empty leaf;
  * completeness (`exit_complete_machine`): a realised transition whose
    signer signs, whose lock time is met (eviction) and whose tree total and
    `evict_after` fit four-byte script numbers has a witness the leaf
    accepts, with the log `exitLog`.

  Checked claims:
  * `exit_refines`, `exit_complete_machine`, `exitCompiled`.
  * `exit_refinement`: `Compiled.refinement` instantiated.
  * `exit_lineage`: along a chain of accepted spends the coin's value is
    the total of a reachable tree, at most the start's, or a named
    escape (a terminal exit or a collision) occurred.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- The depth-2 `EXIT_1` taptree: its one leaf. -/
def exitTree : TapTree Unit := .leaf ()

/-- The taptree's Merkle root. -/
def exitRoot : List UInt8 := exitTree.root fun _ => exitLeaf.key

/-- The named events under which an accepted spend of tree `t` need not be
its transition: a collision of the CCV commitment at some old root and
`t`'s, a node-hash or leaf-hash collision, or a leaf record hashing to the
empty leaf. -/
def ExitCollision (t : Tree2) : Prop :=
  (∃ r, Collision (fun d => ccvSpk d exitRoot) r (root2 t).hash) ∨ NodeCollision ∨
    LeafCollision ∨ EmptyLeafHash

/-- The key that authorises an exit: the evictor's or the owner's. -/
def exitKey (l : Leaf) (evict : Bool) : List UInt8 := if evict then l.evictorKey else l.ownerKey

/-- The log of an exit of leaf `l` at position `p`: the deduction at output
1, the input check, and unless the tree is now empty the default check of
output 0. -/
def exitLog (t : Tree2) (p : Fin 4) (ctx : SpendContext) : List CcvEvent :=
  match t p with
  | none => []
  | some l =>
    if (root2 (remove t p)).hash = emptyHash2 then
      [⟨.deduct, 1, l.amount⟩, ⟨.checkInput, ctx.index, 0⟩]
    else
      [⟨.deduct, 1, l.amount⟩, ⟨.checkInput, ctx.index, 0⟩,
        ⟨.default, 0, ctx.amount - l.amount⟩]

/-- `PADZ`'s padding of `x`: the zero bytes up to four, then as many as `x`
has. -/
def padItems (x : List UInt8) : List (List UInt8) :=
  [List.replicate x.length 0, List.replicate (4 - x.length) 0]

/-- A level's nine witness items for sibling `sib`, direction `dir` and
accumulator sums `a` (new) and `b` (old). -/
def levelItems (sib : Node) (dir : List UInt8) (a b : Nat) : List (List UInt8) :=
  padItems (ScriptNum.encode sib.sum) ++ [ScriptNum.encode sib.sum, sib.hash, dir] ++
    padItems (ScriptNum.encode a) ++ padItems (ScriptNum.encode b)

/-- A direction item. -/
def dirItem (b : Bool) : List UInt8 := if b then [1] else []

/-- The 37 stack items of an exit of leaf `l` at position `p` of tree `t`,
evicting or not, with signature `sig`. -/
def exitStack (t : Tree2) (p : Fin 4) (evict : Bool) (l : Leaf) (sig : List UInt8) :
    List (List UInt8) :=
  let m := l.amount.toNat
  let c0 := (sibLow t p).sum
  let c1 := (sibHigh t p).sum
  [dirItem evict, sig] ++ padItems (ScriptNum.encode l.evictAfter.toNat) ++
    [ScriptNum.encode l.evictAfter.toNat] ++ padItems (ScriptNum.encode m) ++
    [ScriptNum.encode m, le32 l.seq, le32 l.nonce, le32 l.evictAfter, l.evictorKey, l.ownerKey,
      l.exitKey, Ext.le64 l.amount] ++
    levelItems (sibLow t p) (dirItem (lowBit p)) 0 m ++
    levelItems (sibHigh t p) (dirItem (highBit p)) (0 + c0) (m + c0) ++
    padItems (ScriptNum.encode (m + c0 + c1 : Nat)) ++ padItems (ScriptNum.encode
        (0 + c0 + c1 : Nat))

/-- The witness an exit reveals for the leaf: the stack items with the
signer's signature on the leaf's signature hash; `none` without a leaf at
the position, a signature hash or a signature. -/
def exitWitness (t : Tree2) (a : Fin 4 × Bool) (ctx : SpendContext) (signer : Signer) :
    Option (List (List UInt8)) :=
  match t a.1 with
  | none => none
  | some l =>
    ((leafSighash ctx exitScript2).bind fun h => signer (exitKey l a.2) h.bytes).map
      fun sig => exitStack t a.1 a.2 l sig

/-- When an exit's witness is accepted: a leaf at the position, the tree's
total and the leaf's `evict_after` below `2 ^ 31`, the oracle's 64-byte
signature on the leaf's signature hash verifies for the authorising key,
and for an eviction the transaction satisfies `evict_after`. -/
def ExitAuthorised (t : Tree2) (a : Fin 4 × Bool) (ctx : SpendContext) (signer : Signer) :
    Prop :=
  ∃ l, t a.1 = some l ∧ total2 t < 2 ^ 31 ∧ l.evictAfter.toNat < 2 ^ 31 ∧
    (∃ h sig, leafSighash ctx exitScript2 = some h ∧ signer (exitKey l a.2) h.bytes = some sig ∧
      sig.length = 64 ∧ Secp256k1.Schnorr.verify (exitKey l a.2) h.bytes sig = true) ∧
    (a.2 = true → (leafEnv ctx exitScript2).lockTimeOk (l.evictAfter.toNat : Int) = true)

/-- Outputs with the same amount and scriptPubKey bytes are equal. -/
theorem txOut_eq {a b : TxOut} (hv : a.value = b.value)
    (hs : a.scriptPubKey.code.val = b.scriptPubKey.code.val) : a = b := by
  rcases a with ⟨va, ⟨⟨ca, ha⟩⟩⟩
  rcases b with ⟨vb, ⟨⟨cb, hb⟩⟩⟩
  simp only at hv hs
  subst hv hs
  rfl

/-- An output of amount `x` paying `p2trScript key` is the payout. -/
theorem eq_payout {o : TxOut} {x : UInt64} {key : List UInt8} (hv : o.value = x)
    (hs : o.scriptPubKey.code.val = p2trScript key) (hk : key.length = 32) : o = payout x key := by
  apply txOut_eq hv
  rw [hs]
  simp only [payout]
  rw [List.take_of_length_le (by simp [p2trScript, hk])]

/-- A 32-byte key operand names itself. -/
theorem ccvNakedKey_of_length {v : TxView} {k : List UInt8} (hk : k.length = 32) :
    ccvNakedKey v k = some k := by
  have h1 : k ≠ [] := by rintro rfl; simp at hk
  have h2 : k ≠ [0x81] := by rintro rfl; simp at hk
  simp [ccvNakedKey, h1, h2, hk]

/-- A natural number whose encoding has at most four bytes is below
`2 ^ 31`. -/
theorem lt_of_encode_length {n : Nat} (h : (ScriptNum.encode (n : Int)).length ≤ 4) :
    n < 2 ^ 31 := by
  have := ScriptNum.abs_decode_lt h
  rw [ScriptNum.decode_encode] at this
  have : (n : Int) < 2 ^ 31 := lt_of_abs_lt (by simpa using this)
  omega

/-- The emptied tree's root hash is the new root the witness proves, given
the witness's siblings match the tree's. -/
theorem newRoot_eq {t : Tree2} {d0 d1 sh0 sh1 : List UInt8} {c0 c1 : Nat} (hc0 : c0 < 2 ^ 31)
    (hc1 : c1 < 2 ^ 31) (g3 : sh0 = (sibLow t (posOf d0 d1)).hash)
    (g4 : Node.enc64 c0 = Node.enc64 (sibLow t (posOf d0 d1)).sum)
    (g5 : sh1 = (sibHigh t (posOf d0 d1)).hash)
    (g6 : Node.enc64 c1 = Node.enc64 (sibHigh t (posOf d0 d1)).sum) :
    exitNewRoot c0 c1 sh0 d0 sh1 d1 = (root2 (remove t (posOf d0 d1))).hash := by
  rw [exitNewRoot_eq hc0 hc1, root2_remove_path, highBit_posOf, lowBit_posOf]
  apply up_hash_congr _ (up_hash_congr _ rfl rfl g3 g4) _ g5 g6
  simp only [up_sum, Node.empty, Nat.zero_add]
  exact g4

set_option maxHeartbeats 4000000 in
-- The proof follows the leaf's meaning through the tree, case by case.
/-- **Refinement of the depth-2 `EXIT_1` leaf.** An accepted spend of a coin
encoding well-formed tree `t` (BIP65 active) is `exitMachine`'s transition
at the position the witness's directions name, evicting exactly when the
witness's selector is `[0x01]`: guarded by the owner's signature, or the
evictor's signature and `evict_after`; paying the leaf's amount to
`P2TR(exit_key)` at output 1; and carrying the emptied tree at output 0
unless it is empty — or one of the named events of `ExitCollision`. -/
theorem exit_refines {t : Tree2} (hwf : WellFormed2 t) {flags : Flags} {ctx : SpendContext}
    {annex : Option (List UInt8)} {w : Int} {ik : List UInt8} {stack : List (List UInt8)}
    {log : List CcvEvent} {coin : TxOut} (hpre : flags.checkLockTimeVerify = true)
    (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (hspkC : ccvSpk (root2 t).hash exitRoot = some coin.scriptPubKey.code.val)
    (hacc : ExitAccepts flags ctx annex w ik exitRoot stack log) :
    (∃ a, exitMachine.Guard () ⟨t, hwf⟩ a (spendOffer exitScript2 ctx annex stack) ∧
      exitMachine.Realises exitRoot () ⟨t, hwf⟩ a ctx.tx.body.outputs.val) ∨
    ExitCollision t := by
  obtain ⟨ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok, ek, a8, ws0, zs0, ss0, sh0,
    d0, wn0, zn0, wo0, zo0, ws1, zs1, ss1, sh1, d1, wn1, zn1, wo1, zo1, ow, oz, nw, nz, m, c0, c1,
    o1, coin', rfl, -, hauth, ⟨ho1, ⟨naked, hn, hspk1⟩, -, ha8⟩, hf, rfl, hl0, hl1, -, -, hcoin',
    hspk, hfin⟩ := hacc
  change ctx.spentOutputs[ctx.index]? = some coin' at hcoin'
  rw [hcoin] at hcoin'
  cases hcoin'
  obtain ⟨hc0, rfl, -, hm, -, -, -, -⟩ := hl0
  obtain ⟨hc1, rfl, -, hmc, -, -, -, -⟩ := hl1
  obtain ⟨-, han, -, -, hpad8, hseq, hnon, hea, hevk, hok, hek⟩ := hf
  have ha8l : a8.length = 8 := by rw [← hpad8]; simp [pad4_length han]
  -- the old root
  by_cases hr : exitOldRoot (joinRecord seq nonce ea evk ok ek a8) m c0 c1 sh0 d0 sh1 d1 =
      (root2 t).hash
  swap
  · exact .inr (.inl ⟨_, hr, hspk.trans hspkC.symm⟩)
  rw [exitOldRoot_eq hm hc0 hmc hc1, root2_path t (posOf d0 d1), highBit_posOf,
    lowBit_posOf] at hr
  rcases path_match (Sha256.sha256_length _) (ofSlot_hash_length _) (sibLow_hash_length _ _)
    (sibHigh_hash_length _ _) hr with hc | ⟨g1, -, g3, g4, g5, g6⟩
  · exact .inr (.inr (.inl hc))
  simp only [leafNodeOf] at g1 g3 g4 g5 g6
  -- the leaf at the position
  cases hslot : t (posOf d0 d1) with
  | none =>
    rw [hslot] at g1
    exact .inr (.inr (.inr (.inr ⟨_, g1⟩)))
  | some l =>
    rw [hslot] at g1
    by_cases hrec : joinRecord seq nonce ea evk ok ek a8 = l.serialize
    swap
    · exact .inr (.inr (.inr (.inl ⟨_, _, hrec, g1⟩)))
    have hwfl := hwf _ l hslot
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      joinRecord_eq_serialize hwfl ha8l hek hok hevk hea hrec
    -- the new root and the next state
    have hnew := newRoot_eq hc0 hc1 g3 g4 g5 g6
    rw [hnew] at hfin
    have hnext : ∀ s', exitMachine.next () ⟨t, hwf⟩ (posOf d0 d1, decide (ie = [1])) = some s' →
        (∃ o, ctx.tx.body.outputs.val[0]? = some o ∧ exitMachine.Encodes exitRoot o s') ∨
          ExitCollision t := by
      intro s' hs'
      simp only [exitMachine] at hs'
      split_ifs at hs' with hemp
      cases hs'
      rcases hfin with ⟨hE, -⟩ | ⟨-, ⟨hl4, -, -⟩, out0, hout, hspk0, hamt0, -⟩
      · rw [← emptyHash2_eq] at hE
        rcases root2_hash_eq_empty hE with hc | hc | hc
        · exact .inr (.inr (.inl hc))
        · exact .inr (.inr (.inr (.inr hc)))
        · exact absurd hc hemp
      · refine .inl ⟨out0, hout, hspk0, ?_⟩
        simp only [exitMachine]
        rw [total2_remove_path]
        apply le64_injective
        rw [← hamt0, pad4_encode_le64 (lt_of_encode_length hl4), Nat.zero_add, UInt64.ofNat_add,
          UInt64.ofNat_add, enc64_inj g4, enc64_inj g6]
    -- output 1
    have hnaked : naked = l.exitKey := by
      rw [ccvNakedKey_of_length hek] at hn; exact (Option.some.inj hn).symm
    subst hnaked
    have ho1v : o1.value = l.amount := le64_injective ha8
    have hpay : o1 = payout l.amount l.exitKey := eq_payout ho1v hspk1 hek
    subst hpay
    by_cases hcol : ExitCollision t
    · exact .inr hcol
    left
    refine ⟨(posOf d0 d1, decide (ie = [1])), ⟨l, hslot, ?_⟩, ?_, ?_⟩
    · -- the guard
      rcases hauth with ⟨rfl, hcltv, ⟨hsne, -, -, hsch⟩, hlen, -, -, hpad⟩ | ⟨rfl, hsne, -, -, hsch⟩
      · simp only [decide_true, ↓reduceIte]
        refine ⟨⟨sig, by simp, hsne, hsch hevk⟩, ?_⟩
        exact lockTime_of_cltv hwfl hpre hcltv hlen hpad
      · simp only [show ([] : List UInt8) ≠ [1] by simp, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨sig, by simp, hsne, hsch hok⟩
    · intro s' hs'
      rcases hnext s' hs' with h | h
      · exact h
      · exact absurd h hcol
    · intro jo hjo
      simp only [exitMachine, hslot, List.mem_singleton] at hjo
      subst hjo
      exact ho1

/-- The witness's position from the direction items of `p` is `p`. -/
theorem posOf_dirItem (p : Fin 4) : posOf (dirItem (lowBit p)) (dirItem (highBit p)) = p := by
  fin_cases p <;> rfl

/-- A direction item is non-empty exactly when its bit is set. -/
theorem dirItem_ne_nil (b : Bool) : decide (dirItem b ≠ []) = b := by cases b <;> rfl

/-- A direction item is a minimal selector. -/
theorem dirItem_sel (b : Bool) : dirItem b = [] ∨ dirItem b = [1] := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

/-- `PADZ`'s padding of a small number's encoding. -/
theorem padOf_encode {n : Nat} (h : n < 2 ^ 31) :
    PadOf (ScriptNum.encode (n : Int)) (List.replicate (4 - (ScriptNum.encode (n : Int)).length) 0)
      (List.replicate (ScriptNum.encode (n : Int)).length 0) :=
  ⟨encode_length_le_four h, rfl, rfl⟩

/-- A small number's encoding is at most four bytes long. -/
theorem encode_length_le_520 {n : Nat} (h : n < 2 ^ 31) :
    (ScriptNum.encode (n : Int)).length ≤ 520 := (encode_length_le_four h).trans (by norm_num)

set_option maxHeartbeats 8000000 in
-- The witness's items and checks are produced one by one.
/-- **Completeness of the depth-2 `EXIT_1` leaf.** For a well-formed tree
`t` encoded by the spent coin, a transition at `(p, evict)` realised by the
outputs and authorised (`ExitAuthorised`) has a witness: the builder's
stack, which the leaf accepts with `exitLog` under any weight covering it,
its sibling hashes having 32 bytes. -/
theorem exit_complete_machine {t : Tree2} (hwf : WellFormed2 t) {a : Fin 4 × Bool}
    {flags : Flags} {ctx : SpendContext} {signer : Signer} {ik : List UInt8} {coin : TxOut}
    (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (henc : exitMachine.Encodes exitRoot coin ⟨t, hwf⟩)
    (hreal : exitMachine.Realises exitRoot () ⟨t, hwf⟩ a ctx.tx.body.outputs.val)
    (hauth : ExitAuthorised t a ctx signer) :
    ∃ stack, exitWitness t a ctx signer = some stack ∧
      ∀ weight : Int, (weightOf stack : Int) ≤ weight →
        ExitSide stack ∧ ExitAccepts flags ctx none weight ik exitRoot stack
            (exitLog t a.1 ctx) := by
  obtain ⟨p, ev⟩ := a
  obtain ⟨l, hslot, htot, heaf, ⟨h, sig, hh, hsig, hlen, hver⟩, hlock⟩ := hauth
  simp only at hslot hlock hh hsig hver
  have hwfl := hwf p l hslot
  obtain ⟨hek, hok, hevk, -⟩ := hwfl
  have htp := total2_path t p
  rw [hslot] at htp
  simp only [Node.ofSlot, Node.ofLeaf] at htp
  set m := l.amount.toNat with hmdef
  set c0 := (sibLow t p).sum with hc0def
  set c1 := (sibHigh t p).sum with hc1def
  have hm : m < 2 ^ 31 := by omega
  have hc0 : c0 < 2 ^ 31 := by omega
  have hc1 : c1 < 2 ^ 31 := by omega
  obtain ⟨hspkC, hval⟩ := henc
  simp only [exitMachine] at hspkC hval
  obtain ⟨hnext, houts⟩ := hreal
  have ho1 : ctx.tx.body.outputs.val[1]? = some (payout l.amount l.exitKey) :=
    houts (1, payout l.amount l.exitKey) (by simp [exitMachine, hslot])
  refine ⟨exitStack t p ev l sig, by simp [exitWitness, hslot, hh, hsig], fun weight hw => ?_⟩
  have hsiglen : (64 : Int) ≤ weight := by
    have : sig.length ≤ weightOf (exitStack t p ev l sig) := by
      simp [weightOf, exitStack]; omega
    omega
  have hsne : sig ≠ [] := by rintro rfl; simp at hlen
  have hchk : (ctx.signatureChecker none
      (some (tapleafHash tapscriptLeafVersion exitScript2))).checkSchnorr sig (exitKey l ev)
        0xFFFFFFFF = true := sigOk_of_signer hh hlen hver
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have : x = (sibLow t p).hash := by simpa [exitStack, levelItems, padItems] using hx.symm
    rw [this]; exact sibLow_hash_length t p
  · have : x = (sibHigh t p).hash := by simpa [exitStack, levelItems, padItems] using hx.symm
    rw [this]; exact sibHigh_hash_length t p
  -- the meaning
  have hroot : exitOldRoot (joinRecord (le32 l.seq) (le32 l.nonce) (le32 l.evictAfter)
      l.evictorKey l.ownerKey l.exitKey (Ext.le64 l.amount)) m c0 c1 (sibLow t p).hash
      (dirItem (lowBit p)) (sibHigh t p).hash (dirItem (highBit p)) = (root2 t).hash := by
    have hn : leafNodeOf (joinRecord (le32 l.seq) (le32 l.nonce) (le32 l.evictAfter)
        l.evictorKey l.ownerKey l.exitKey (Ext.le64 l.amount)) m = Node.ofSlot (some l) := by
      simp [leafNodeOf, Node.ofSlot, Node.ofLeaf, joinRecord, Leaf.serialize, List.append_assoc,
        hmdef]
    rw [exitOldRoot_eq hm hc0 (by omega) hc1, dirItem_ne_nil, dirItem_ne_nil, root2_path t p,
      hslot, hn]
  have hnewroot : exitNewRoot c0 c1 (sibLow t p).hash (dirItem (lowBit p)) (sibHigh t p).hash
      (dirItem (highBit p)) = (root2 (remove t p)).hash := by
    rw [exitNewRoot_eq hc0 hc1, dirItem_ne_nil, dirItem_ne_nil, root2_remove_path]
  refine ⟨dirItem ev, sig, _, _, ScriptNum.encode (l.evictAfter.toNat : Int), _, _,
    ScriptNum.encode (m : Int), le32 l.seq, le32 l.nonce, le32 l.evictAfter, l.evictorKey,
    l.ownerKey, l.exitKey, Ext.le64 l.amount, _, _, ScriptNum.encode (c0 : Int), (sibLow t p).hash,
    dirItem (lowBit p), _, _, _, _, _, _, ScriptNum.encode (c1 : Int), (sibHigh t p).hash,
    dirItem (highBit p), _, _, _, _, _, _, _, _, m, c0, c1, payout l.amount l.exitKey, coin,
    rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, hcoin, ?_, ?_⟩
  · -- item sizes
    have e1 := encode_length_le_four heaf
    have e2 := encode_length_le_four hm
    have e3 := encode_length_le_four hc0
    have e4 := encode_length_le_four hc1
    have e5 := encode_length_le_four (a := 0 + c0) (by omega)
    have e6 := encode_length_le_four (a := m + c0) (by omega)
    have e7 := encode_length_le_four (a := m + c0 + c1) (by omega)
    have e8 := encode_length_le_four (a := 0 + c0 + c1) (by omega)
    have e9 := encode_length_le_four (a := 0) (by norm_num)
    have d1 : ∀ b, (dirItem b).length ≤ 1 := fun b => by cases b <;> simp [dirItem]
    have h0 := sibLow_hash_length t p
    have h1 := sibHigh_hash_length t p
    have hl32 : ∀ x : UInt32, (le32 x).length = 4 := fun _ => by simp [le32]
    have hl64 : (Ext.le64 l.amount).length = 8 := by simp [Ext.le64]
    have hd0 := d1 ev
    have hd1 := d1 (lowBit p)
    have hd2 := d1 (highBit p)
    intro x hx
    simp only [exitStack, levelItems, padItems, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [List.length_replicate, hl32, hl64, hek, hok, hevk, h0, h1, hlen, ← hmdef,
      ← hc0def, ← hc1def]) <;> omega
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
    change l.amount ≤ (TxView.ofSpend ctx ik exitRoot).amount
    rw [TxView.ofSpend_amount]
    simp only [SpendContext.amount, hcoin, Option.map_some, Option.getD_some, hval]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · -- the leaf record
    refine ⟨⟨m, hm, rfl⟩, encode_length_le_four hm, rfl, rfl, ?_, by simp [le32],
      by simp [le32], by simp [le32], hevk, hok, hek⟩
    rw [pad4_encode_le64 hm, hmdef, UInt64.ofNat_toNat]
  · exact ⟨hc0, rfl, by norm_num, hm, padOf_encode hc0, padOf_encode (by norm_num),
      padOf_encode hm, dirItem_sel _⟩
  · exact ⟨hc1, rfl, by omega, by omega, padOf_encode hc1, padOf_encode (by omega),
      padOf_encode (by omega), dirItem_sel _⟩
  · exact padOf_encode (by omega)
  · -- the old amount
    rw [TxView.ofSpend_amount]
    simp only [SpendContext.amount, hcoin, Option.map_some, Option.getD_some, hval]
    rw [pad4_encode_le64 (by omega)]
    congr 2
    omega
  · -- the old root
    change ccvSpk _ exitRoot = _
    rw [hroot]
    exact hspkC
  · -- the new root
    simp only [exitLog, hslot]
    by_cases hE : (root2 (remove t p)).hash = emptyHash2
    · simp only [hE, ↓reduceIte]
      refine .inl ⟨by rw [hnewroot, hE], ?_⟩
      simp [deductEvent, payout, TxView.ofSpend]
    · simp only [hE, ↓reduceIte]
      have hne : ¬ isEmpty2 (remove t p) := by
        intro hemp
        apply hE
        have : root2 (remove t p) = Node.emptyAt 2 := by
          simp only [root2, hemp 0, hemp 1, hemp 2, hemp 3]; rfl
        rw [this, emptyHash2_eq]
      obtain ⟨out0, hout, hspk0, hval0⟩ := hnext ⟨remove t p, wellFormed2_remove hwf p⟩
        (by simp [exitMachine, hne])
      simp only [exitMachine] at hspk0 hval0
      refine .inr ⟨by rw [hnewroot]; exact hE, padOf_encode (by omega), out0, hout,
        by rw [hnewroot]; exact hspk0, ?_, ?_⟩
      · rw [hval0, pad4_encode_le64 (by omega), total2_remove_path]
        congr 2
        omega
      · simp [deductEvent, payout, TxView.ofSpend, SpendContext.amount, TxView.amount]

/-- **layertree's depth-2 `EXIT_1`, compiled.** The machine `exitMachine`
realised by the one-leaf taptree `{EXIT_1}`, with both obligations
discharged by `exit_refines` and `exit_complete_machine`. -/
def exitCompiled : Compiled ExtOpcodes.layertree exitMachine where
  leaf _ := exitLeaf
  tree := exitTree
  depth_le := by simp [exitTree, TapTree.depth]
  Collision _ s _ _ := ExitCollision s.1
  witness _ s a ctx signer := exitWitness s.1 a ctx signer
  Authorised _ s a ctx signer := ExitAuthorised s.1 a ctx signer
  log _ s a ctx := exitLog s.1 a.1 ctx
  refines := by
    intro _ _ s _ _ _ _ _ _ _ _ hpre hcoin henc _ hacc _
    exact exit_refines s.2 hpre hcoin henc.1 hacc
  complete := by
    intro _ _ s _ _ _ _ _ _ _ hcoin henc _ hreal hauth
    exact exit_complete_machine s.2 hcoin henc hreal hauth

/-- **Refinement for `EXIT_1`.** If input `i` of a transaction passing the
extended rule (layertree's table; WITNESS, TAPROOT and BIP65 active) spends a
coin encoding a well-formed tree, by a script path, the spend is a guarded
`EXIT_1` transition realised by the outputs, or one of the named events. -/
theorem exit_refinement {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
    {coins : List Coin} {tx : Tx} {i : Nat} {coin : Coin} {s : exitMachine.State}
    (hlen : coins.length = tx.body.inputs.val.length) (hcoin : coins[i]? = some coin)
    (henc : exitMachine.Encodes exitCompiled.merkleRoot coin.output s)
    (hok : xTxCheck flags ExtOpcodes.layertree coins tx = true)
    (hkey : NoKeyPathSpend ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i)
      (coin.output.scriptPubKey.code.val.drop 2)) :
    exitCompiled.Transition s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) ∨
      exitCompiled.SpendCollision s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) :=
  exitCompiled.refinement hwitness htaproot (fun _ _ => hcltv) hlen hcoin henc hok hkey

/-- **The chain-level corollary for `EXIT_1`.** Along any chain of accepted
spends from a coin encoding well-formed tree `t₀`, the last coin encodes a
tree reachable from `t₀` whose total is at most `t₀`'s, and the coin's value
is that tree's total (as a 64-bit amount) — or some step of the chain made
a terminal exit from a reachable tree, or exhibits one of the named events
(`ExitCollision`, or a commitment collision of the tree's output). -/
theorem exit_lineage {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
    {t₀ : exitMachine.State} {steps : List SpendStep} {c c' : TxOut}
    (henc : exitMachine.Encodes exitCompiled.merkleRoot c t₀)
    (hch : Chain ExtOpcodes.layertree flags c steps c') :
    (∃ t : exitMachine.State, exitMachine.Reachable t₀ t ∧ total2 t.1 ≤ total2 t₀.1 ∧
        c'.value = UInt64.ofNat (total2 t.1) ∧ exitMachine.Encodes exitCompiled.merkleRoot c' t) ∨
      exitCompiled.Escape t₀ steps := by
  rcases exitCompiled.lineage hwitness htaproot (fun _ _ => hcltv) Relation.ReflTransGen.refl
    henc hch with ⟨t, hr, he⟩ | h
  · exact .inl ⟨t, hr, reachable_total hr, he.2, he⟩
  · exact .inr h

end LeanScript.Layertree
