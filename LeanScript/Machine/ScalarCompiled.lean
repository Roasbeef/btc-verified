import LeanScript.Machine.ScalarLeaf
import LeanScript.Machine.Compiled

/-!
  # Scalar-state machines, compiled once for all

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  A clause list `sp : ScalarSpec` and a commitment offset `offset` define a
  one-transition machine (`ScalarSpec.machine`): the state is a count and an
  amount; a coin commits to the script number `count + offset`; the
  transition is guarded by a signature of `sp.key`, the lock time
  `sp.lock` if any, and a count whose commitment fits four bytes; it adds
  `sp.step` to the count and keeps the amount.

  `ScalarSpec.compiled sp hwf offset` is its `Compiled` value, with the
  leaf `ScalarSpec.leaf` and both obligations discharged here, once, for
  every well-formed clause list. A machine written with these clauses
  needs no script proof of its own: refinement, completeness and lineage
  (`Compiled.refinement`, `Compiled.completeness`, `Compiled.lineage`)
  apply to it directly. The one named collision is the counter's: the
  data the witness proves the input against differs from the state's
  commitment while `ccvSpk` agrees.

  Checked claims:
  * `ScalarSpec.compiled`: the `Compiled` obligations for every well-formed
    clause list and offset.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

namespace ScalarSpec

variable (sp : ScalarSpec)

/-- The data a state commits to: the script number `count + offset`. -/
def commitOf (offset : Nat) (s : Nat × UInt64) : List UInt8 :=
  ScriptNum.encode ((s.1 : Int) + offset)

/-- The one-transition machine of a clause list: guarded by the key's
signature, the lock time if any, and a commitment that fits four bytes; it
adds `step` to the count and keeps the amount. -/
def machine (offset : Nat) : Machine where
  State := Nat × UInt64
  Label := Unit
  Arg _ := Unit
  Guard _ s _ offer := offer.signed sp.key ∧ (∀ t, sp.lock = some t → offer.absolute t) ∧
    s.1 + offset < 2 ^ 31
  next _ s _ := some (s.1 + sp.step, s.2)
  outs _ _ _ := []
  value s := s.2
  commit := commitOf offset

variable {sp}

/-- The compiled leaf of a well-formed clause list, as an extended leaf:
its meaning is `Accepts`, its flag precondition BIP65. -/
def leaf (hwf : sp.WellFormed) : XLeafSpec ExtOpcodes.layertree where
  script := sp.script
  Pre flags := flags.checkLockTimeVerify = true
  Accepts _ ctx annex weight _ merkleRoot stack log :=
    sp.Accepts ctx annex weight merkleRoot stack log
  Side _ _ _ _ _ _ _ := True
  sound hpre h := sound hwf hpre h
  complete _ _ h := complete hwf h

/-- The script tree: the one leaf. -/
def tree : TapTree Unit := .leaf ()

/-- The Merkle root of the compiled tree. -/
def root (hwf : sp.WellFormed) : List UInt8 := tree.root fun _ => (leaf hwf).key

/-- What a spend's witness reveals: the oracle's signature on the leaf's
signature hash and the state's commitment; `none` without one. -/
def witness (sp : ScalarSpec) (offset : Nat) (s : Nat × UInt64) (ctx : SpendContext)
    (signer : Signer) : Option (List (List UInt8)) :=
  ((leafSighash ctx sp.script).bind fun h => signer sp.key h.bytes).map
    fun sig => [sig, commitOf offset s]

/-- The witness builder succeeds and is accepted: the commitment fits four
bytes, the lock time holds, and the oracle signs the leaf's signature hash
with a verifying 64-byte signature. -/
def Authorised (sp : ScalarSpec) (offset : Nat) (s : Nat × UInt64) (ctx : SpendContext)
    (signer : Signer) : Prop :=
  s.1 + offset < 2 ^ 31 ∧ (∀ t, sp.lock = some t → ctx.checkLockTime t = true) ∧
    ∃ h sig, leafSighash ctx sp.script = some h ∧ signer sp.key h.bytes = some sig ∧
      sig.length = 64 ∧ Secp256k1.Schnorr.verify sp.key h.bytes sig = true

private theorem read_commitOf {offset : Nat} {s : Nat × UInt64} {n : Int}
    (h : ScriptNum.read false 4 (commitOf offset s) = some n) :
    n = (s.1 : Int) + offset ∧ s.1 + offset < 2 ^ 31 := by
  have hb := ScriptNum.abs_lt_of_read_eq_some h
  obtain ⟨-, -, hd⟩ := (ScriptNum.read_eq_some_iff _ _ _ _).mp h
  rw [commitOf, ScriptNum.decode_encode] at hd
  subst hd
  refine ⟨rfl, ?_⟩
  have : ((s.1 : Int) + offset) < 2 ^ 31 := lt_of_abs_lt (by simpa using hb)
  omega

private theorem read_commitOf_of_lt {offset : Nat} {s : Nat × UInt64}
    (h : s.1 + offset < 2 ^ 31) :
    ScriptNum.read false 4 (commitOf offset s) = some ((s.1 : Int) + offset) :=
  ScriptNum.read_encode false (ScriptNum.encode_length_le (k := 4)
    (by rw [abs_of_nonneg (by omega)]; push_cast; omega))

/-- **Scalar-state machines, compiled.** For every well-formed clause list
and commitment offset, the compiled leaf discharges the `Compiled`
obligations of the clause list's machine: refinement (an accepted spend is
the guarded, realised transition or a collision of `d ↦ ccvSpk d m` at the
witness's data and the state's commitment) and completeness (an authorised,
realised transition has a witness the leaf accepts). -/
def compiled (hwf : sp.WellFormed) (offset : Nat) :
    Compiled ExtOpcodes.layertree (sp.machine offset) where
  leaf _ := leaf hwf
  tree := tree
  depth_le := by simp [tree, TapTree.depth]
  Collision _ s _ stack := ∃ sig x, stack = [sig, x] ∧
    Collision (fun d => ccvSpk d (root hwf)) x (commitOf offset s)
  witness _ s _ ctx signer := witness sp offset s ctx signer
  Authorised _ s _ ctx signer := Authorised sp offset s ctx signer
  log _ _ _ ctx := ScalarSpec.log ctx
  refines := by
    intro ℓ _ s flags ctx annex weight ik stack log coin _ hcoin henc _ hacc _
    obtain ⟨sig, x, n, coin', out, rfl, hsig, -, -, -, hsch, hlock, hn, hcoin', hspkIn, hout,
      hspkOut, hamt, rfl⟩ := hacc
    rw [hcoin] at hcoin'
    cases hcoin'
    obtain ⟨hspk, hval⟩ := henc
    by_cases hx : x = commitOf offset s
    · subst hx
      obtain ⟨rfl, hlt⟩ := read_commitOf hn
      refine .inl ⟨(), ⟨⟨sig, by simp, hsig, Env.tapscript_sigOk_eq_true.mpr hsch⟩,
        fun t ht => hlock t ht, hlt⟩,
        fun s' hs' => ?_, by simp [machine], fun _ h => by cases h⟩
      simp only [machine] at hs'
      cases hs'
      refine ⟨out, hout, ?_, ?_⟩
      · simp only [machine, commitOf]
        rw [← hspkOut]
        exact congrArg (fun n : Int => ccvSpk (ScriptNum.encode n) _) (by push_cast; ring)
      · simp [machine, hamt, hval]
    · exact .inr ⟨sig, x, rfl, hx, hspkIn.trans hspk.symm⟩
  complete := by
    intro ℓ _ s _ flags ctx signer ik coin _ hcoin henc _ hreal hauth
    obtain ⟨hlt, hlock, h, sig, hh, hsig, hlen, hver⟩ := hauth
    refine ⟨[sig, commitOf offset s], by simp [witness, hh, hsig],
      fun weight hw => ⟨trivial, ?_⟩⟩
    obtain ⟨hnext, -⟩ := hreal
    obtain ⟨out, hout, hspkOut, hvalOut⟩ := hnext _ rfl
    obtain ⟨hspk, hval⟩ := henc
    have hne : sig ≠ [] := by rintro rfl; simp at hlen
    have hcl : (commitOf offset s).length ≤ 4 := ScriptNum.encode_length_le (k := 4)
      (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
    have hw' : (64 : Int) ≤ weight := by
      have := hw
      simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen] at this
      omega
    refine ⟨sig, commitOf offset s, (s.1 : Int) + offset, coin, out, rfl, hne, by omega,
      by omega, by omega, Env.tapscript_sigOk_eq_true.mp (sigOk_of_signer hh hlen hver), hlock,
      read_commitOf_of_lt hlt, hcoin,
      hspk, hout, ?_, ?_, rfl⟩
    · simp only [machine, commitOf] at hspkOut
      rw [← hspkOut]
      exact congrArg (fun n : Int => ccvSpk (ScriptNum.encode n) _) (by push_cast; ring)
    · simp only [machine] at hvalOut hval; rw [hvalOut, hval]

end ScalarSpec

end LeanScript
