import LeanScript.TapOutput
import BtcLean.Script.Spend.Properties

/-!
  # Spending a compiled Taproot output

  The tree layer's correctness, for every tree shape and every leaf
  interface instance (`LeafSpec exec`), in two parts:

  1. **Commitment** (independent of leaf execution). Every leaf's generated
     control block parses to the leaf's version, the output parity, the
     internal key and the leaf's path, and proves the leaf script against
     the output key (`verifyScriptPath_of_mem_controls`). Conversely, a
     control block that proves some script against the output key is the
     generated control block of a leaf committed as that script, or a
     collision is extracted (`mem_controls_or_collision`): either a second
     (internal key, merkle root) pair tweaking to the output key, or a
     tagged-hash collision between an input the control block's merkle walk
     hashes and one the tree hashes. `CommitmentBinding` rules both out.
  2. **The output-level theorem**, for `verifyTaprootWith exec` and, with the
     stock rule, for `verifyScript` on the compiled scriptPubKey with an
     empty scriptSig: a spend is accepted exactly on the key path
     (`KeyPathAccepts`: after annex removal a single signature that
     `checkSchnorrSignature` accepts under the output key over the key-path
     signature hash, annex committed) or on a script path of the tree
     (`ScriptPathAccepts`: the witness is stack items, a leaf's script and
     that leaf's generated control block, and the leaf `Accepts` the items
     under the witness's annex and weight). The accepted direction needs no
     hypothesis but extracts a collision; the iff takes `CommitmentBinding`,
     each leaf's flag precondition and side condition.

  Checked claims:
  * `compile_internalKey_length`, `compile_depth_le`, `compile_tweak`,
    `compile_castToBool`: what a successful compilation guarantees.
  * `verifyScriptPath_of_mem_controls`, `parse_of_mem_controls`: generated
    control blocks parse and verify, for every leaf of every tree.
  * `mem_controls_or_collision`, `mem_controls_of_verifyScriptPath`:
    completeness of the description, by collision extraction and under
    `CommitmentBinding`.
  * `accepted_cases`: an accepted spend is a key-path spend, a script-path
    spend of a leaf of the tree, or exhibits a commitment collision.
  * `accepted_of_keyPath`, `accepted_of_scriptPath`: both kinds of spend are
    accepted (the script path under the leaf's precondition and side
    condition).
  * `verifyTaprootWith_iff`, `verifyScript_iff`: the output-level theorem.
  * `holds_of_verifyScript`: an accepted spend is a key-path spend or makes
    some leaf's stack-free meaning hold.
  * `scriptPath_of_verifyScript`: when the key path is unspendable, an
    accepted spend is a script-path spend.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Taproot

namespace TapOutput

variable {exec : LeafExec}

/-! ## What compilation guarantees -/

private theorem compile_parts {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) :
    d.internalKey.length = 32 ∧ d.depth ≤ ControlBlock.maxPathLength ∧
      tweakPubKey d.internalKey d.merkleRoot = some (odd, q) ∧ castToBool q = true := by
  unfold compile at hc
  split_ifs at hc with hwf
  simp only [wellFormed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  split at hc
  · rename_i odd' q' htw
    split_ifs at hc with ht
    cases hc
    exact ⟨hwf.1, hwf.2, htw, ht⟩
  · cases hc

/-- A compiled output has a 32-byte internal key. -/
theorem compile_internalKey_length {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) : d.internalKey.length = 32 := (compile_parts hc).1

/-- A compiled output's tree is at most 128 levels deep. -/
theorem compile_depth_le {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) : d.depth ≤ ControlBlock.maxPathLength :=
  (compile_parts hc).2.1

/-- A compiled output's key is its internal key tweaked towards its merkle
root. -/
theorem compile_tweak {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) : tweakPubKey d.internalKey d.merkleRoot = some (odd, q) :=
  (compile_parts hc).2.2.1

/-- A compiled output's key is true as a stack element. -/
theorem compile_castToBool {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) : castToBool q = true := (compile_parts hc).2.2.2

/-- A compiled output's key is 32 bytes. -/
theorem compile_outputKey_length {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) : q.length = 32 :=
  tweakPubKey_outputKey_length (compile_tweak hc)

/-! ## Leaves, paths and control blocks of an output -/

/-- A leaf listed with a path is a leaf of the output. -/
theorem mem_leaves_of_mem_paths {d : TapOutput exec} {leaf : LeafSpec exec}
    {path : List (List UInt8)} (h : (leaf, path) ∈ d.paths) : leaf ∈ d.leaves := by
  unfold paths at h; unfold leaves
  split at h
  · cases h
  · exact TapTree.mem_leaves_of_mem_paths _ h

/-- Walking a leaf's path from its `TapLeaf` hash reaches the output's merkle
root. -/
theorem merkleRootOfPath_of_mem_paths {d : TapOutput exec} {leaf : LeafSpec exec}
    {path : List (List UInt8)} (h : (leaf, path) ∈ d.paths) :
    merkleRootOfPath (tapLeafHash leaf.version leaf.script) path = d.merkleRoot := by
  unfold paths at h; unfold merkleRoot
  split at h
  · cases h
  · exact TapTree.merkleRootOfPath_of_mem_paths LeafSpec.key h

/-- A leaf's path has 32-byte elements and is no longer than the tree's
depth. -/
theorem path_wellFormed {d : TapOutput exec} {leaf : LeafSpec exec} {path : List (List UInt8)}
    (h : (leaf, path) ∈ d.paths) : (∀ e ∈ path, e.length = 32) ∧ path.length ≤ d.depth := by
  unfold paths at h; unfold depth
  split at h
  · cases h
  · exact ⟨TapTree.path_element_length _ h, TapTree.path_length_le_depth _ h⟩

/-- A pair is a leaf with its control block exactly when the leaf has a path
and the control block is built from the leaf version, parity, internal key
and that path. -/
theorem mem_controls_iff {d : TapOutput exec} {odd : Bool} {leaf : LeafSpec exec}
    {control : List UInt8} :
    (leaf, control) ∈ d.controls odd ↔
      ∃ path, (leaf, path) ∈ d.paths ∧
        control = controlBlock leaf.version odd d.internalKey path := by
  simp only [controls, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨l, p, hm, rfl, rfl⟩; exact ⟨p, hm, rfl⟩
  · rintro ⟨p, hm, rfl⟩; exact ⟨leaf, p, hm, rfl, rfl⟩

/-- Every generated control block of a compiled output parses to the leaf's
version, the output key's parity, the internal key and the leaf's path. -/
theorem parse_of_mem_controls {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {leaf : LeafSpec exec} {control : List UInt8}
    (h : (leaf, control) ∈ d.controls odd) :
    ∃ path, (leaf, path) ∈ d.paths ∧
      ControlBlock.parse control = some ⟨leaf.version, odd, d.internalKey, path⟩ := by
  obtain ⟨path, hp, rfl⟩ := mem_controls_iff.mp h
  obtain ⟨hlen, hdepth⟩ := path_wellFormed hp
  exact ⟨path, hp, parse_controlBlock (land_fe_of_validVersion leaf.validVersion) odd
    (compile_internalKey_length hc) hlen (hdepth.trans (compile_depth_le hc))⟩

/-- **Every leaf's control block verifies.** For a compiled output, every
leaf's generated control block proves the leaf's script against the output
key. -/
theorem verifyScriptPath_of_mem_controls {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {leaf : LeafSpec exec} {control : List UInt8}
    (h : (leaf, control) ∈ d.controls odd) : verifyScriptPath q control leaf.script = true := by
  obtain ⟨path, hp, hparse⟩ := parse_of_mem_controls hc h
  rw [verifyScriptPath_eq_true_iff]
  refine ⟨compile_outputKey_length hc, _, hparse, ?_⟩
  simp only [ControlBlock.merkleRoot]
  rw [merkleRootOfPath_of_mem_paths hp]
  exact compile_tweak hc

/-! ## Completeness of the description -/

/-- A commitment collision for a control block and a script against an
output: the control block parses, and either its (internal key, merkle root)
pair is a different pair tweaking to the same output key as the output's,
or its merkle walk hashes an input that collides under the tagged hash with
a distinct input of the output's tree. -/
def CommitmentCollision (d : TapOutput exec) (control script : List UInt8) : Prop :=
  ∃ cb, ControlBlock.parse control = some cb ∧
    (Collision tweakedKeyOf (cb.internalKey, cb.merkleRoot script) (d.internalKey, d.merkleRoot) ∨
      ∃ x ∈ d.hashInputs, ∃ y ∈ TapTree.pathInputs cb.leafVersion script cb.path,
        Collision TapTree.taggedHashOf y x)

/-- **Completeness of the description, by collision extraction.** If a
control block proves a script against a compiled output's key, then it is
the generated control block of a leaf of the output whose script it is, or
it exhibits a commitment collision. -/
theorem mem_controls_or_collision {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {control script : List UInt8}
    (h : verifyScriptPath q control script = true) :
    (∃ leaf, (leaf, control) ∈ d.controls odd ∧ leaf.script = script) ∨
      CommitmentCollision d control script := by
  obtain ⟨-, cb, hcb, htw⟩ := (verifyScriptPath_eq_true_iff _ _ _).mp h
  have hours := compile_tweak hc
  by_cases hkey : (cb.internalKey, cb.merkleRoot script) = (d.internalKey, d.merkleRoot)
  · simp only [Prod.mk.injEq] at hkey
    obtain ⟨hik, hroot⟩ := hkey
    rw [hik, hroot, hours] at htw
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at htw
    have hpath := fun e he => ControlBlock.parse_path_element_length hcb (e := e) he
    have hlen32 : (cb.merkleRoot script).length = 32 :=
      merkleRootOfPath_length_of_length _ (tapLeafHash_length _ _)
    unfold merkleRoot at hroot
    split at hroot
    · rw [hroot] at hlen32; cases hlen32
    · rename_i t ht
      rcases TapTree.exists_mem_paths_or_collision LeafSpec.key hpath hroot with
        ⟨a, ha, hk⟩ | ⟨x, hx, y, hy, hcol⟩
      · simp only [LeafSpec.key, Prod.mk.injEq] at hk
        refine .inl ⟨a, ?_, hk.2⟩
        rw [mem_controls_iff]
        refine ⟨cb.path, by simp [paths, ht, ha], ?_⟩
        rw [eq_controlBlock_of_parse hcb, hk.1, htw, hik]
      · exact .inr ⟨cb, hcb, .inr ⟨x, by simp [hashInputs, ht, hx], y, hy, hcol⟩⟩
  · refine .inr ⟨cb, hcb, .inl ⟨hkey, ?_⟩⟩
    simp [tweakedKeyOf, htw, hours]

/-- Under `CommitmentBinding`, a commitment collision is impossible. -/
theorem not_commitmentCollision {d : TapOutput exec} (hbind : d.CommitmentBinding)
    (control script : List UInt8) : ¬ CommitmentCollision d control script := by
  rintro ⟨cb, -, ⟨hne, heq⟩ | ⟨x, hx, y, -, hne, heq⟩⟩
  · exact hne (hbind.1 _ heq)
  · exact hne (hbind.2 x hx y heq)

/-- **Completeness of the description.** Under `CommitmentBinding`, a
control block that proves a script against a compiled output's key is the
generated control block of a leaf of the output whose script it is. -/
theorem mem_controls_of_verifyScriptPath {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) (hbind : d.CommitmentBinding) {control script : List UInt8}
    (h : verifyScriptPath q control script = true) :
    ∃ leaf, (leaf, control) ∈ d.controls odd ∧ leaf.script = script :=
  (mem_controls_or_collision hc h).resolve_right (not_commitmentCollision hbind _ _)

/-! ## The output-level theorem -/

/-- A script-path spend of a leaf of the output: after annex removal the
witness is stack items (bottom first), the leaf's script and its generated
control block, and the leaf accepts the items under the witness's annex and
its serialized size plus 50 as weight. -/
def ScriptPathAccepts (d : TapOutput exec) (odd : Bool) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) : Prop :=
  ∃ leaf control stack, (leaf, control) ∈ d.controls odd ∧
    Taproot.stripAnnex witness = stack.reverse ++ [leaf.script, control] ∧
    leaf.Accepts flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50) stack

/-- **Accepted spends, by collision extraction.** If every leaf's flag
precondition holds, a spend of a compiled output accepted by
`verifyTaprootWith exec` is a key-path spend, a script-path spend of a leaf
of the output, or reveals a script and control block that exhibit a
commitment collision. -/
theorem accepted_cases {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {ctx : SpendContext} {witness : List (List UInt8)}
    (h : verifyTaprootWith exec flags ctx witness q = .ok ()) :
    KeyPathAccepts ctx witness q ∨ ScriptPathAccepts d odd flags ctx witness ∨
      ∃ (control script : List UInt8) (stack : List (List UInt8)),
        Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
        CommitmentCollision d control script := by
  rcases (verifyTaprootWith_eq_ok_iff exec flags ctx witness q).mp h with
    hkey | ⟨control, script, stack, cb, hs, hcb, hv, hexec⟩
  · exact .inl hkey
  · rcases mem_controls_or_collision hc hv with ⟨leaf, hm, rfl⟩ | hcol
    · obtain ⟨path, hp, hparse⟩ := parse_of_mem_controls hc hm
      rw [hcb] at hparse
      cases hparse
      exact .inr (.inl ⟨leaf, control, stack, hm, hs,
        leaf.sound (hpre leaf (mem_leaves_of_mem_paths hp)) hexec⟩)
    · exact .inr (.inr ⟨control, script, stack, hs, hcol⟩)

/-- A key-path spend is accepted by `verifyTaprootWith exec`. -/
theorem accepted_of_keyPath {ctx : SpendContext} {witness : List (List UInt8)} {q : List UInt8}
    (flags : Flags) (h : KeyPathAccepts ctx witness q) :
    verifyTaprootWith exec flags ctx witness q = .ok () :=
  (verifyTaprootWith_eq_ok_iff exec flags ctx witness q).mpr (.inl h)

/-- A script-path spend of a leaf of a compiled output whose items the leaf
accepts is accepted by `verifyTaprootWith exec`, given the leaf's flag
precondition and side condition. -/
theorem accepted_of_scriptPath {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} {ctx : SpendContext}
    {witness : List (List UInt8)} {leaf : LeafSpec exec} {control : List UInt8}
    {stack : List (List UInt8)} (hm : (leaf, control) ∈ d.controls odd)
    (hs : Taproot.stripAnnex witness = stack.reverse ++ [leaf.script, control])
    (hpre : leaf.Pre flags)
    (hside : leaf.Side flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50)
      stack)
    (h : leaf.Accepts flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50)
      stack) :
    verifyTaprootWith exec flags ctx witness q = .ok () := by
  obtain ⟨path, -, hparse⟩ := parse_of_mem_controls hc hm
  exact (verifyTaprootWith_eq_ok_iff exec flags ctx witness q).mpr (.inr
    ⟨control, leaf.script, stack, _, hs, hparse, verifyScriptPath_of_mem_controls hc hm,
      leaf.complete hpre hside h⟩)

/-- **The output-level theorem, for any leaf execution.** For a compiled
output under `CommitmentBinding`, with every leaf's flag precondition, and
every leaf's side condition for the stack items a witness of that leaf would
carry, `verifyTaprootWith exec` accepts a witness exactly when it is a
key-path spend or a script-path spend of a leaf of the output. -/
theorem verifyTaprootWith_iff {d : TapOutput exec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) (hbind : d.CommitmentBinding) {flags : Flags}
    (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) {ctx : SpendContext}
    {witness : List (List UInt8)}
    (hside : ∀ leaf ∈ d.leaves, ∀ control stack,
      Taproot.stripAnnex witness = stack.reverse ++ [leaf.script, control] →
      leaf.Side flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50) stack) :
    verifyTaprootWith exec flags ctx witness q = .ok () ↔
      KeyPathAccepts ctx witness q ∨ ScriptPathAccepts d odd flags ctx witness := by
  constructor
  · intro h
    rcases accepted_cases hc hpre h with h | h | ⟨c, s, st, -, hcol⟩
    · exact .inl h
    · exact .inr h
    · exact absurd hcol (not_commitmentCollision hbind _ _)
  · rintro (h | ⟨leaf, control, stack, hm, hs, ha⟩)
    · exact accepted_of_keyPath flags h
    · obtain ⟨path, hp, -⟩ := parse_of_mem_controls hc hm
      have hl := mem_leaves_of_mem_paths hp
      exact accepted_of_scriptPath hc hm hs (hpre leaf hl) (hside leaf hl control stack hs) ha

/-- **The output-level theorem through `verifyScript`.** For an output
compiled against the stock leaf execution, under `CommitmentBinding`, with
WITNESS and TAPROOT active, every leaf's flag precondition, and every leaf's
side condition for the stack items a witness of that leaf would carry, the
spend rule accepts the compiled scriptPubKey `OP_1 <q>` with an empty
scriptSig exactly when the witness is a key-path spend (one signature, after
annex removal, accepted under `q` over the key-path signature hash, which
commits to the annex) or a script-path spend of a leaf of the output (stack
items, the leaf's script and its generated control block, and the leaf
accepts the items under the witness's annex and weight). -/
theorem verifyScript_iff {d : TapOutput stockExec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) (hbind : d.CommitmentBinding) {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) (ctx : SpendContext)
    (witness : List (List UInt8))
    (hside : ∀ leaf ∈ d.leaves, ∀ control stack,
      Taproot.stripAnnex witness = stack.reverse ++ [leaf.script, control] →
      leaf.Side flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50) stack) :
    verifyScript flags ctx [] (scriptPubKey q) witness = .ok () ↔
      KeyPathAccepts ctx witness q ∨ ScriptPathAccepts d odd flags ctx witness := by
  rw [scriptPubKey, verifyScript_eq_verifyTaproot hwitness htaproot ctx
    (compile_outputKey_length hc) (compile_castToBool hc), verifyTaproot_eq_verifyTaprootWith]
  exact verifyTaprootWith_iff hc hbind hpre hside

/-- **The stack-free corollary.** Under `CommitmentBinding`, with WITNESS and
TAPROOT active and every leaf's flag precondition, a spend of a compiled
stock output that `verifyScript` accepts is a key-path spend, or a script
path through some leaf of the output whose stack-free meaning holds for the
spend's stack items and annex. -/
theorem holds_of_verifyScript {d : TapOutput stockExec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) (hbind : d.CommitmentBinding) {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) {ctx : SpendContext}
    {witness : List (List UInt8)}
    (h : verifyScript flags ctx [] (scriptPubKey q) witness = .ok ()) :
    KeyPathAccepts ctx witness q ∨
      ∃ leaf ∈ d.leaves, ∃ stack, leaf.Holds ctx (Taproot.annex? witness) stack := by
  rw [scriptPubKey, verifyScript_eq_verifyTaproot hwitness htaproot ctx
    (compile_outputKey_length hc) (compile_castToBool hc), verifyTaproot_eq_verifyTaprootWith]
    at h
  rcases accepted_cases hc hpre h with h | ⟨leaf, control, stack, hm, -, ha⟩ | ⟨_, _, _, -, hcol⟩
  · exact .inl h
  · obtain ⟨path, hp, -⟩ := parse_of_mem_controls hc hm
    exact .inr ⟨leaf, mem_leaves_of_mem_paths hp, stack, leaf.holds_of_accepts ha⟩
  · exact absurd hcol (not_commitmentCollision hbind _ _)

/-- **Unspendable key path.** Under `CommitmentBinding`, with WITNESS and
TAPROOT active and every leaf's flag precondition, if the spend's witness is
not a key-path spend (the assumption an output with a nothing-up-my-sleeve
internal key provides), an accepted spend of a compiled stock output is a
script-path spend of a leaf of the output. -/
theorem scriptPath_of_verifyScript {d : TapOutput stockExec} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) (hbind : d.CommitmentBinding) {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) {ctx : SpendContext}
    {witness : List (List UInt8)} (hnokey : ¬ KeyPathAccepts ctx witness q)
    (h : verifyScript flags ctx [] (scriptPubKey q) witness = .ok ()) :
    ScriptPathAccepts d odd flags ctx witness := by
  rw [scriptPubKey, verifyScript_eq_verifyTaproot hwitness htaproot ctx
    (compile_outputKey_length hc) (compile_castToBool hc), verifyTaproot_eq_verifyTaprootWith]
    at h
  rcases accepted_cases hc hpre h with h | h | ⟨_, _, _, -, hcol⟩
  · exact absurd h hnokey
  · exact h
  · exact absurd hcol (not_commitmentCollision hbind _ _)

end TapOutput

end LeanScript
