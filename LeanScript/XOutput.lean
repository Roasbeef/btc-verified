import LeanScript.XLeafSpec
import LeanScript.OutputSpend
import LeanScript.OutputSatisfy

/-!
  # Taproot outputs under the extended rule set

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  An `XOutput ops` is a Taproot output whose script tree has extended
  leaves (`XLeafSpec ops`). Its commitment is that of the stock output
  with the same internal key and the same leaf bytes (`toStock`, each leaf
  replaced by its raw image), so compilation, control blocks and the
  collision-extraction theorem of the tree layer (`TapOutput.lean`,
  `OutputSpend.lean`) apply unchanged.

  **The output-level theorem for extended outputs** (`accepted_cases`): a
  spend that `xVerifyTaproot` accepts with a log is a key-path spend (and
  the log is empty), or a script-path spend through a leaf of the tree
  whose generated control block is in the witness and whose `Accepts`
  holds of the stack items and that log under the output's internal key and
  Merkle root, or the witness exhibits a commitment collision of the stock
  image (`TapOutput.CommitmentCollision`: a second (internal key, Merkle
  root) pair tweaking to the output key, or a tagged-hash collision between
  the control block's Merkle walk and the tree). `xScriptCheck_cases` lifts
  it to the extended transaction judgment for an input spending
  `OP_1 <q>`; `accepted_of_scriptPath` is the converse for a leaf.

  An unspendable key path (a nothing-up-my-sleeve internal key, or one
  derived from it by data tweaks) is a cryptographic assumption about the
  key, not a fact any computation shows: mathematically every point has
  valid signatures. It is therefore never a hypothesis about all
  witnesses (which would be false and make a theorem vacuous) but about
  the spend at hand: `NoKeyPathSpend ctx witness q`, the witness is not a
  key-path spend.

  Checked claims:
  * `merkleRoot_toStock`, `paths_toStock`, `leaves_toStock`: the stock
    image commits to the same tree.
  * `xVerifyScript_p2tr`: an extended spend of `OP_1 <32 bytes>` accepted
    with a log has an empty scriptSig, a true output key, and is accepted
    by `xVerifyTaproot` with the same log (with WITNESS and TAPROOT).
  * `xVerifyScript_eq_xVerifyTaproot`: with an empty scriptSig and a true
    32-byte key, the extended spend rule is `xVerifyTaproot`.
  * `accepted_cases`: the output-level theorem, by collision extraction.
  * `scriptPath_of_accepted`: with no key-path spend, the same without the
    key-path case.
  * `accepted_of_scriptPath`: a leaf's generated control block with stack
    items the leaf accepts under its side condition is accepted, with the
    accepted log.
  * `xScriptCheck_cases`: the output-level theorem for an input of a
    transaction passing the extended script judgment.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Taproot BtcLean.Script.Ext

/-- A Taproot output with extended leaves: an x-only internal key and a
script tree. -/
structure XOutput (ops : ExtOpcodes) where
  /-- The 32-byte x-only internal key. -/
  internalKey : List UInt8
  /-- The script tree. -/
  tree : TapTree (XLeafSpec ops)

/-- The witness of a spend is not a key-path spend under the output key:
the per-spend form of "the key path is unspendable". -/
def NoKeyPathSpend (ctx : SpendContext) (witness : List (List UInt8)) (outputKey : List UInt8) :
    Prop :=
  ¬ KeyPathAccepts ctx witness outputKey

/-- An input passing the extended script judgment with a log ran
`xVerifyScript` on its scriptSig, the spent coin's scriptPubKey and its
witness, with that log. -/
theorem xVerifyScript_of_xScriptCheck {flags : Flags} {ops : ExtOpcodes} {coins : List Coin}
    {tx : Tx} {i : Nat} {coin : Coin} {log : List CcvEvent} (hcoin : coins[i]? = some coin)
    (h : xScriptCheck flags ops coins i tx = some log) :
    ∃ input, tx.body.inputs.val[i]? = some input ∧
      xVerifyScript ops flags ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
        coin.output.scriptPubKey.code.val (tx.inputWitness i) = .ok log := by
  unfold xScriptCheck at h
  split_ifs at h
  rw [hcoin] at h
  split at h
  · rename_i input c hin hc
    cases hc
    refine ⟨input, hin, ?_⟩
    split at h
    · rename_i l hl; cases h; exact hl
    · cases h
  · rename_i hne
    cases hin : tx.body.inputs.val[i]? with
    | none => simp at h
    | some input => exact (hne input coin hin rfl).elim

namespace XOutput

variable {ops : ExtOpcodes}

/-- The stock output with the same internal key and the same leaf bytes. -/
def toStock (d : XOutput ops) : TapOutput stockExec :=
  ⟨d.internalKey, some (d.tree.map XLeafSpec.toRaw)⟩

/-- The output's Merkle root. -/
def merkleRoot (d : XOutput ops) : List UInt8 := d.tree.root XLeafSpec.key

/-- The output's leaves with their Merkle paths. -/
def paths (d : XOutput ops) : List (XLeafSpec ops × List (List UInt8)) :=
  d.tree.paths XLeafSpec.key

/-- The output's leaves. -/
def leaves (d : XOutput ops) : List (XLeafSpec ops) := d.tree.leaves

/-- Compile the output: the parity and output key of its stock image. -/
def compile (d : XOutput ops) : Option (Bool × List UInt8) := d.toStock.compile

/-- A leaf's control block for an output key parity and Merkle path. -/
def control (d : XOutput ops) (odd : Bool) (path : List (List UInt8)) : List UInt8 :=
  TapOutput.controlBlock tapscriptLeafVersion odd d.internalKey path

private theorem key_comp_toRaw :
    (LeafSpec.key ∘ XLeafSpec.toRaw : XLeafSpec ops → UInt8 × List UInt8) = XLeafSpec.key := by
  funext l; rfl

/-- The stock image commits to the output's Merkle root. -/
theorem merkleRoot_toStock (d : XOutput ops) : d.toStock.merkleRoot = d.merkleRoot := by
  simp [toStock, TapOutput.merkleRoot, merkleRoot, TapTree.root_map, key_comp_toRaw]

/-- The stock image's paths are the output's, with raw leaves. -/
theorem paths_toStock (d : XOutput ops) :
    d.toStock.paths = d.paths.map fun p => (p.1.toRaw, p.2) := by
  simp [toStock, TapOutput.paths, paths, TapTree.paths_map, key_comp_toRaw]

/-- The stock image's leaves are the output's raw leaves. -/
theorem leaves_toStock (d : XOutput ops) : d.toStock.leaves = d.leaves.map XLeafSpec.toRaw := by
  simp [toStock, TapOutput.leaves, leaves, TapTree.leaves_map]

/-- A commitment collision of the output: one of its stock image. -/
def CommitmentCollision (d : XOutput ops) (control script : List UInt8) : Prop :=
  TapOutput.CommitmentCollision d.toStock control script

/-- A script-path spend of a leaf of the output with a log: after annex
removal the witness is stack items (bottom first), the leaf's script and
its generated control block, and the leaf accepts the items and the log
under the witness's annex and weight and the output's internal key and
Merkle root. -/
def ScriptPathAccepts (d : XOutput ops) (odd : Bool) (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (log : List CcvEvent) : Prop :=
  ∃ leaf path stack, (leaf, path) ∈ d.paths ∧
    Taproot.stripAnnex witness = stack.reverse ++ [leaf.script, d.control odd path] ∧
    leaf.Accepts flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50)
      d.internalKey d.merkleRoot stack log

private theorem mem_paths_of_toStock {d : XOutput ops} {leaf : LeafSpec stockExec}
    {path : List (List UInt8)} (h : (leaf, path) ∈ d.toStock.paths) :
    ∃ x, (x, path) ∈ d.paths ∧ leaf = x.toRaw := by
  rw [paths_toStock, List.mem_map] at h
  obtain ⟨⟨x, p⟩, hm, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨x, hm, rfl⟩

private theorem toStock_mem_paths {d : XOutput ops} {x : XLeafSpec ops}
    {path : List (List UInt8)} (h : (x, path) ∈ d.paths) : (x.toRaw, path) ∈ d.toStock.paths := by
  rw [paths_toStock, List.mem_map]
  exact ⟨(x, path), h, rfl⟩

/-- **The output-level theorem for extended outputs, by collision
extraction.** If every leaf's flag precondition holds, a spend of a compiled
extended output that `xVerifyTaproot` accepts with a log is a key-path spend
with the empty log, a script-path spend of a leaf of the output accepted
with that log, or reveals a script and control block that exhibit a
commitment collision. -/
theorem accepted_cases {d : XOutput ops} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {ctx : SpendContext} {witness : List (List UInt8)} {log : List CcvEvent}
    (h : xVerifyTaproot ops flags ctx witness q = .ok log) :
    (KeyPathAccepts ctx witness q ∧ log = []) ∨ d.ScriptPathAccepts odd flags ctx witness log ∨
      ∃ (control script : List UInt8) (stack : List (List UInt8)),
        Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
        d.CommitmentCollision control script := by
  rw [xVerifyTaproot_eq_verifyTaprootRun,
    verifyTaprootRun_eq_ok_iff liftSpend_eq_ok_iff] at h
  rcases h with hk | ⟨control, script, stack, cb, hs, hcb, hv, hrun⟩
  · exact .inl hk
  · rcases TapOutput.mem_controls_or_collision hc hv with ⟨leaf', hm, hscript⟩ | hcol
    · obtain ⟨path, hp, hparse⟩ := TapOutput.parse_of_mem_controls hc hm
      obtain ⟨x, hx, rfl⟩ := mem_paths_of_toStock hp
      rw [hcb] at hparse
      cases hparse
      have hctl := TapOutput.eq_controlBlock_of_parse hcb
      have hroot : merkleRootOfPath (tapLeafHash tapscriptLeafVersion x.script) path =
          d.merkleRoot := by
        have := TapOutput.merkleRootOfPath_of_mem_paths hp
        rw [merkleRoot_toStock] at this
        exact this
      have hscript' : script = x.script := hscript.symm
      subst hscript'
      rw [xRun_of_tapscript ops rfl] at hrun
      simp only [ControlBlock.merkleRoot, XLeafSpec.version_toRaw] at hrun
      rw [hroot] at hrun
      have hmem : x ∈ d.leaves := TapTree.mem_leaves_of_mem_paths _ hx
      exact .inr (.inl ⟨x, path, stack, hx, by rw [hs, hctl]; rfl,
        x.sound (hpre x hmem) hrun⟩)
    · exact .inr (.inr ⟨control, script, stack, hs, hcol⟩)

/-- With no key-path spend, a spend of a compiled extended output that
`xVerifyTaproot` accepts with a log is a script-path spend of a leaf
accepted with that log, or exhibits a commitment collision. -/
theorem scriptPath_of_accepted {d : XOutput ops} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {ctx : SpendContext} {witness : List (List UInt8)} {log : List CcvEvent}
    (hnokey : NoKeyPathSpend ctx witness q)
    (h : xVerifyTaproot ops flags ctx witness q = .ok log) :
    d.ScriptPathAccepts odd flags ctx witness log ∨
      ∃ (control script : List UInt8) (stack : List (List UInt8)),
        Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
        d.CommitmentCollision control script := by
  rcases accepted_cases hc hpre h with ⟨hk, -⟩ | h | h
  · exact absurd hk hnokey
  · exact .inl h
  · exact .inr h

/-- A leaf's generated control block of a compiled extended output parses
to leaf version `0xc0`, the parity, the internal key and the leaf's
path. -/
theorem parse_control {d : XOutput ops} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {leaf : XLeafSpec ops} {path : List (List UInt8)}
    (hm : (leaf, path) ∈ d.paths) :
    ControlBlock.parse (d.control odd path) =
      some ⟨tapscriptLeafVersion, odd, d.internalKey, path⟩ := by
  have hdepth := TapOutput.compile_depth_le hc
  simp only [toStock, TapOutput.depth, TapTree.depth_map] at hdepth
  exact TapOutput.parse_controlBlock (by decide) odd (TapOutput.compile_internalKey_length hc)
    (TapTree.path_element_length _ hm) ((TapTree.path_length_le_depth _ hm).trans hdepth)

/-- A leaf's Merkle path walks from its `TapLeaf` hash to the output's
Merkle root. -/
theorem merkleRootOfPath_of_mem_paths {d : XOutput ops} {leaf : XLeafSpec ops}
    {path : List (List UInt8)} (hm : (leaf, path) ∈ d.paths) :
    merkleRootOfPath (tapLeafHash tapscriptLeafVersion leaf.script) path = d.merkleRoot :=
  TapTree.merkleRootOfPath_of_mem_paths XLeafSpec.key hm

/-- **A leaf of the output is spendable.** A witness whose stack items (with
the leaf's script and its generated control block) the leaf accepts with a
log, under its flag precondition and side condition, is accepted by
`xVerifyTaproot` with that log. -/
theorem accepted_of_scriptPath {d : XOutput ops} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} {ctx : SpendContext}
    {witness : List (List UInt8)} {log : List CcvEvent} {leaf : XLeafSpec ops}
    {path : List (List UInt8)} {stack : List (List UInt8)} (hm : (leaf, path) ∈ d.paths)
    (hs : Taproot.stripAnnex witness = stack.reverse ++ [leaf.script, d.control odd path])
    (hpre : leaf.Pre flags)
    (hside : leaf.Side flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50)
      d.internalKey d.merkleRoot stack)
    (h : leaf.Accepts flags ctx (Taproot.annex? witness) (witnessSerializedSize witness + 50)
      d.internalKey d.merkleRoot stack log) :
    xVerifyTaproot ops flags ctx witness q = .ok log := by
  have hm' : (leaf.toRaw, d.control odd path) ∈ d.toStock.controls odd :=
    TapOutput.mem_controls_iff.mpr ⟨path, toStock_mem_paths hm, by rfl⟩
  rw [xVerifyTaproot_eq_verifyTaprootRun, verifyTaprootRun_eq_ok_iff liftSpend_eq_ok_iff]
  have hv := TapOutput.verifyScriptPath_of_mem_controls (d := d.toStock) hc hm'
  rw [XLeafSpec.script_toRaw] at hv
  refine .inr ⟨d.control odd path, leaf.script, stack,
    ⟨tapscriptLeafVersion, odd, d.internalKey, path⟩, hs, parse_control hc hm, hv, ?_⟩
  rw [xRun_of_tapscript ops (cb := ⟨tapscriptLeafVersion, odd, d.internalKey, path⟩) rfl]
  simp only [ControlBlock.merkleRoot]
  rw [merkleRootOfPath_of_mem_paths hm]
  exact leaf.complete hpre hside h

private theorem verifyLegacyStacks_p2tr (flags : Flags) (checker : SignatureChecker)
    {q : List UInt8} (hlen : q.length = 32) :
    verifyLegacyStacks flags checker [] (0x51 :: 0x20 :: q) =
      if castToBool q then .ok [] else .error .evalFalse := by
  have h20 : (0x20 : UInt8) = UInt8.ofNat q.length := by rw [hlen]; rfl
  rw [h20]
  simp [verifyLegacyStacks, Interpreter.eval_nil,
    eval_witnessProgramScript (op := 0x51) (program := q) _ _ (by decide) (by decide)
      (by omega)]

/-- With WITNESS and TAPROOT active, an empty scriptSig and a 32-byte
output key that is true as a stack element, the extended spend rule on
`OP_1 <q>` is `xVerifyTaproot`. -/
theorem xVerifyScript_eq_xVerifyTaproot {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {q : List UInt8}
    (hlen : q.length = 32) (htrue : castToBool q = true) (witness : List (List UInt8)) :
    xVerifyScript ops flags ctx [] (0x51 :: 0x20 :: q) witness =
      xVerifyTaproot ops flags ctx witness q := by
  have hprogram : witnessProgram? (0x51 :: 0x20 :: q) = some (1, q) := by
    simp [witnessProgram?, hlen]
  have hp2sh : isPayToScriptHash (0x51 :: 0x20 :: q) = false := by
    simp [isPayToScriptHash]
  unfold xVerifyScript
  rw [verifyLegacyStacks_p2tr flags _ hlen]
  simp only [htrue, ite_true, hwitness, hprogram, hp2sh, xVerifyWitnessProgram, hlen, htaproot]
  cases xVerifyTaproot ops flags ctx witness q <;> simp [Except.map]

/-- With WITNESS and TAPROOT active, an extended spend of `OP_1 <q>` (`q` of
32 bytes) accepted with a log has an empty scriptSig and an output key that
is true as a stack element, and `xVerifyTaproot` accepts it with the same
log. -/
theorem xVerifyScript_p2tr {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {ctx : SpendContext} {scriptSig q : List UInt8}
    (hlen : q.length = 32) {witness : List (List UInt8)} {log : List CcvEvent}
    (h : xVerifyScript ops flags ctx scriptSig (0x51 :: 0x20 :: q) witness = .ok log) :
    scriptSig = [] ∧ castToBool q = true ∧ xVerifyTaproot ops flags ctx witness q = .ok log := by
  have hprogram : witnessProgram? (0x51 :: 0x20 :: q) = some (1, q) := by
    simp [witnessProgram?, hlen]
  by_cases hs : scriptSig = []
  · subst hs
    by_cases htrue : castToBool q = true
    · rw [xVerifyScript_eq_xVerifyTaproot hwitness htaproot ctx hlen htrue] at h
      exact ⟨rfl, htrue, h⟩
    · unfold xVerifyScript at h
      rw [verifyLegacyStacks_p2tr flags _ hlen] at h
      simp [htrue] at h
  · exfalso
    unfold xVerifyScript at h
    cases hl : verifyLegacyStacks flags (ctx.signatureChecker Option.none Option.none) scriptSig
        (0x51 :: 0x20 :: q) with
    | error e => rw [hl] at h; cases h
    | ok stack =>
      rw [hl] at h
      simp [hwitness, hprogram, hs] at h

/-- **The output-level theorem for an input of a transaction.** If input
`i` spends a coin paying `OP_1 <q>` for a compiled extended output, the
transaction's input passes the extended script judgment with a log, WITNESS
and TAPROOT are active and every leaf's flag precondition holds, then the
input's witness is a key-path spend with the empty log, a script-path spend
of a leaf of the output accepted with that log, or reveals a script and
control block that exhibit a commitment collision. -/
theorem xScriptCheck_cases {d : XOutput ops} {odd : Bool} {q : List UInt8}
    (hc : d.compile = some (odd, q)) {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags)
    {coins : List Coin} {tx : Tx} {i : Nat} {coin : Coin} {log : List CcvEvent}
    (hcoin : coins[i]? = some coin)
    (hspk : coin.output.scriptPubKey.code.val = TapOutput.scriptPubKey q)
    (h : xScriptCheck flags ops coins i tx = some log) :
    (KeyPathAccepts ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) q ∧ log = []) ∨
      d.ScriptPathAccepts odd flags ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) log ∨
      ∃ (control script : List UInt8) (stack : List (List UInt8)),
        Taproot.stripAnnex (tx.inputWitness i) = stack.reverse ++ [script, control] ∧
        d.CommitmentCollision control script := by
  obtain ⟨input, -, hv⟩ := xVerifyScript_of_xScriptCheck hcoin h
  rw [hspk] at hv
  obtain ⟨-, -, ht⟩ := xVerifyScript_p2tr hwitness htaproot
    (TapOutput.compile_outputKey_length hc) hv
  exact accepted_cases hc hpre ht

end XOutput

end LeanScript
