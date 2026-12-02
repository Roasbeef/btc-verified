import LeanScript.Machine.Lineage
import LeanScript.Machine.Examples.CounterLeaf
import LeanScript.Surface.Machine

/-!
  # A counter, end to end

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  The smallest state machine of layer (c): the state is a count `n` and an
  amount; the one transition, authorised by a key, moves to `n + 1` and keeps
  the amount. A coin of state `(n, amount)` commits to the script number
  `n + 1` (never empty, so BIP 443's data tweak always applies) and carries
  the amount. The program leaf is `CounterLeaf.lean`'s, proved against the
  extended interpreter in both directions.

  The machine is written with the `machine` block, which elaborates to the
  `Machine` structure (`counterMachine_guard` and its neighbours restate
  each field as the hand-written term, by `Iff.rfl` and `rfl`). Its one
  transition is `script external`: the leaf below is written and proved by
  hand. The `compiled` block `counterLeaves` names that leaf and supplies
  the tree and its depth bound.

  The compilation's obligations are discharged here (`counter`): refinement
  reads the transition off `CounterAccepts`, with one named collision — the
  data the witness proves the input against differs from the state's
  commitment while `ccvSpk` agrees (a collision of the map
  `d ↦ ccvSpk d m` at the two data, which `Ext.Collision.ccvSpk_eq_extract`
  further splits into SHA-256, `TapTweak` and key-map collisions);
  completeness builds the witness `[sig, commitment]` from a signing oracle.

  Checked claims:
  * `counter_reachable`: in the abstract machine every reachable state has a
    count at least the start's and the start's amount.
  * `counter_lineage`: along any chain of accepted spends from a coin of the
    counter at `(n₀, v₀)`, the last coin encodes a state with count at least
    `n₀` and amount `v₀`, or some step of the chain exhibits a collision at
    its own inputs (the counter has no terminal transition).
  * `counter_refinement`, `counter_completeness`: the generic theorems,
    instantiated.
-/

namespace LeanScript.Machine.Examples

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

variable (key : List UInt8) (hk : key.length = 32)

/-- The counter leaf as a leaf of the extended rule set. -/
def counterLeaf : XLeafSpec ExtOpcodes.layertree where
  script := counterScript key
  Pre _ := True
  Accepts _ ctx annex weight _ merkleRoot stack log :=
    CounterAccepts key ctx annex weight merkleRoot stack log
  Side _ _ _ _ _ _ _ := True
  sound _ h := counter_sound hk h
  complete _ _ h := counter_complete hk h

/-- The data a counter state commits to: the script number `n + 1`. -/
def counterCommit (s : Nat × UInt64) : List UInt8 := ScriptNum.encode ((s.1 : Int) + 1)

/-- The counter as an abstract machine: one transition, guarded by a
signature of `key` and a count whose successor fits four bytes. -/
machine counterMachine (key : List UInt8) where
  state (count : Nat) (amount : UInt64)
  value := amount
  commit := counterCommit (count, amount)
  | bump =>
      requires sig key, count + 1 < 2 ^ 31
      next (count + 1, amount)
      script external

/-- The counter's program leaf, by label. -/
compiled counterLeaves (key : List UInt8) (hk : key.length = 32) for counterMachine key where
  | bump => counterLeaf key hk

/-- The counter's script tree: its one leaf. -/
def counterTree : TapTree counterMachine.Label := counterLeaves.tree

/-- The counter tree's Merkle root. -/
def counterRoot : List UInt8 := counterTree.root fun _ => (counterLeaf key hk).key

/-- What a counter spend's witness reveals for the leaf; `none` without a
signature hash or signature. -/
def counterWitness (s : Nat × UInt64) (ctx : SpendContext) (signer : Signer) :
    Option (List (List UInt8)) :=
  ((leafSighash ctx (counterScript key)).bind fun h => signer key h.bytes).map
    fun sig => [sig, counterCommit s]

/-- The oracle signs the leaf's signature hash with a 64-byte signature
that verifies, and the count's successor fits four bytes. -/
def CounterAuthorised (s : Nat × UInt64) (ctx : SpendContext) (signer : Signer) : Prop :=
  s.1 + 1 < 2 ^ 31 ∧ ∃ h sig, leafSighash ctx (counterScript key) = some h ∧
    signer key h.bytes = some sig ∧ sig.length = 64 ∧
    Secp256k1.Schnorr.verify key h.bytes sig = true

private theorem read_counterCommit {s : Nat × UInt64} {n : Int}
    (h : ScriptNum.read false 4 (counterCommit s) = some n) :
    n = (s.1 : Int) + 1 ∧ s.1 + 1 < 2 ^ 31 := by
  have hb := ScriptNum.abs_lt_of_read_eq_some h
  obtain ⟨-, -, hd⟩ := (ScriptNum.read_eq_some_iff _ _ _ _).mp h
  rw [counterCommit, ScriptNum.decode_encode] at hd
  subst hd
  refine ⟨rfl, ?_⟩
  have : ((s.1 : Int) + 1) < 2 ^ 31 := lt_of_abs_lt (by simpa using hb)
  omega

private theorem read_counterCommit_of_lt {s : Nat × UInt64} (h : s.1 + 1 < 2 ^ 31) :
    ScriptNum.read false 4 (counterCommit s) = some ((s.1 : Int) + 1) :=
  ScriptNum.read_encode false (ScriptNum.encode_length_le (k := 4)
    (by rw [abs_of_nonneg (by omega)]; push_cast; omega))

/-- The counter's guard is a signature of `key` and a count whose successor
fits four bytes. -/
theorem counterMachine_guard (s : Nat × UInt64) (offer : Offer) :
    (counterMachine key).Guard .bump s () offer ↔ offer.signed key ∧ s.1 + 1 < 2 ^ 31 :=
  Iff.rfl

/-- The counter's step increments the count and keeps the amount. -/
theorem counterMachine_next (s : Nat × UInt64) :
    (counterMachine key).next .bump s () = some (s.1 + 1, s.2) := rfl

/-- The counter requires no outputs and creates no children. -/
theorem counterMachine_outs (s : Nat × UInt64) :
    (counterMachine key).outs .bump s () = [] ∧ (counterMachine key).children .bump s () = [] :=
  ⟨rfl, rfl⟩

/-- A counter coin carries the state's amount and commits to `counterCommit`. -/
theorem counterMachine_value_commit (s : Nat × UInt64) :
    (counterMachine key).value s = s.2 ∧ (counterMachine key).commit s = counterCommit s :=
  ⟨rfl, rfl⟩

/-- **The counter, compiled.** -/
def counter : Compiled ExtOpcodes.layertree (counterMachine key) where
  leaf _ := counterLeaf key hk
  tree := counterTree
  depth_le := counterLeaves.depth_le
  Collision _ s _ stack := ∃ sig x, stack = [sig, x] ∧
    Collision (fun d => ccvSpk d (counterRoot key hk)) x (counterCommit s)
  witness _ s _ ctx signer := counterWitness key s ctx signer
  Authorised _ s _ ctx signer := CounterAuthorised key s ctx signer
  log _ _ _ ctx := counterLog ctx
  refines := by
    intro ℓ _ s flags ctx annex weight ik stack log coin _ hcoin henc _ hacc _
    obtain ⟨sig, x, n, coin', out, rfl, hsig, -, -, -, hsch, hn, hcoin', hspkIn, hout, hspkOut,
      hamt, rfl⟩ := hacc
    rw [hcoin] at hcoin'
    cases hcoin'
    obtain ⟨hspk, hval⟩ := henc
    by_cases hx : x = counterCommit s
    · subst hx
      obtain ⟨rfl, hlt⟩ := read_counterCommit hn
      refine .inl ⟨(), ⟨⟨sig, by simp, hsig, Env.tapscript_sigOk_eq_true.mpr hsch⟩, hlt⟩,
        fun s' hs' => ?_,
        by simp [counterMachine], fun _ h => by cases h⟩
      simp only [counterMachine] at hs'
      cases hs'
      refine ⟨out, hout, ?_, ?_⟩
      · simp only [counterMachine, counterCommit]
        rw [← hspkOut]
        exact congrArg (fun n : Int => ccvSpk (ScriptNum.encode n) _) (by push_cast; ring)
      · simp [counterMachine, hamt, hval]
    · exact .inr ⟨sig, x, rfl, hx, hspkIn.trans hspk.symm⟩
  complete := by
    intro ℓ _ s _ flags ctx signer ik coin _ hcoin henc _ hreal hauth
    obtain ⟨hlt, h, sig, hh, hsig, hlen, hver⟩ := hauth
    refine ⟨[sig, counterCommit s], by simp [counterWitness, hh, hsig],
      fun weight hw => ⟨trivial, ?_⟩⟩
    obtain ⟨hnext, -⟩ := hreal
    obtain ⟨out, hout, hspkOut, hvalOut⟩ := hnext _ rfl
    obtain ⟨hspk, hval⟩ := henc
    have hne : sig ≠ [] := by rintro rfl; simp at hlen
    have hcl : (counterCommit s).length ≤ 4 := ScriptNum.encode_length_le (k := 4)
      (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
    have hw' : (64 : Int) ≤ weight := by
      have := hw
      simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen] at this
      omega
    refine ⟨sig, counterCommit s, (s.1 : Int) + 1, coin, out, rfl, hne, by omega, by omega,
      by omega, Env.tapscript_sigOk_eq_true.mp (sigOk_of_signer hh hlen hver),
      read_counterCommit_of_lt hlt, hcoin, hspk, hout,
      ?_, ?_, rfl⟩
    · simp only [counterMachine, counterCommit] at hspkOut
      rw [← hspkOut]
      exact congrArg (fun n : Int => ccvSpk (ScriptNum.encode n) _) (by push_cast; ring)
    · simp only [counterMachine] at hvalOut hval; rw [hvalOut, hval]

/-- In the abstract counter every reachable state has a count at least the
start's and the start's amount. -/
theorem counter_reachable {s₀ s : Nat × UInt64} (h : (counterMachine key).Reachable s₀ s) :
    s₀.1 ≤ s.1 ∧ s.2 = s₀.2 :=
  Machine.reachable_inv (M := counterMachine key) (fun s => s₀.1 ≤ s.1 ∧ s.2 = s₀.2)
    ⟨le_rfl, rfl⟩ (fun s s' ⟨h₁, h₂⟩ ⟨_, _, _, _, hn⟩ => by
      rcases hn with hn | ⟨j, hj⟩
      · simp only [counterMachine] at hn
        cases hn; exact ⟨by simp only; omega, h₂⟩
      · cases hj) h

/-- **Refinement, for the counter.** -/
theorem counter_refinement {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat} {coin : Coin}
    {s : Nat × UInt64} (hlen : coins.length = tx.body.inputs.val.length)
    (hcoin : coins[i]? = some coin)
    (henc : (counterMachine key).Encodes (counter key hk).merkleRoot coin.output s)
    (hok : xTxCheck flags ExtOpcodes.layertree coins tx = true)
    (hkey : NoKeyPathSpend ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i)
      (coin.output.scriptPubKey.code.val.drop 2)) :
    (counter key hk).Transition s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) ∨
      (counter key hk).SpendCollision s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) :=
  (counter key hk).refinement hwitness htaproot (fun _ _ => trivial) hlen hcoin henc hok hkey

/-- **The counter's lineage.** Along any chain of accepted spends from a
coin encoding `(n₀, v₀)`, the last coin encodes a state whose count is at
least `n₀` and whose amount is `v₀`, or some step of the chain exhibits a
collision for a state its spent coin encodes. -/
theorem counter_lineage {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {s₀ : Nat × UInt64} {steps : List SpendStep}
    {c c' : TxOut} (henc : (counterMachine key).Encodes (counter key hk).merkleRoot c s₀)
    (hch : Chain ExtOpcodes.layertree flags c steps c') :
    (∃ s : Nat × UInt64, s₀.1 ≤ s.1 ∧ s.2 = s₀.2 ∧
        (counterMachine key).Encodes (counter key hk).merkleRoot c' s) ∨
      ∃ st ∈ steps, ∃ s, (counterMachine key).Reachable s₀ s ∧
        (∃ coin, st.coins[st.index]? = some coin ∧
          (counterMachine key).Encodes (counter key hk).merkleRoot coin.output s) ∧
        (counter key hk).SpendCollision s st.context st.witness := by
  rcases (counter key hk).lineage hwitness htaproot (fun _ _ => trivial)
    Relation.ReflTransGen.refl henc hch with ⟨s, hr, he⟩ | ⟨st, hst, s, hr, hc, hesc⟩
  · exact .inl ⟨s, (counter_reachable key hr).1, (counter_reachable key hr).2, he⟩
  · rcases hesc with ⟨_, _, _, _, _, hn⟩ | hcol
    · simp [counterMachine] at hn
    · exact .inr ⟨st, hst, s, hr, hc, hcol⟩

end LeanScript.Machine.Examples
