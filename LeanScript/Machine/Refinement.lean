import LeanScript.Machine.Compiled

/-!
  # Refinement and completeness of a compiled machine

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  The two generic theorems of layer (c), for every machine `M` and every
  compilation `C : Compiled ops M`.

  **Refinement** (`Compiled.refinement`). If input `i` of a transaction
  spends a coin that encodes state `s` under the compiled tree's root, the
  transaction passes the extended transaction check `xTxCheck` (every
  input's script under the extended rule, and BIP 443's transaction-wide
  amount rule over all inputs' logs), WITNESS and TAPROOT are active, every
  leaf's flag precondition holds, the coins are the transaction's inputs'
  (`coins.length` is the input count), and the input's witness is not a
  key-path spend (`NoKeyPathSpend`, the per-spend form of an unspendable
  key path), then the witness reveals the leaf of some label `ℓ` of the
  tree with stack items for which some argument makes `ℓ`'s guard true
  (for the offer of those items) and the transaction's outputs realise the
  transition (output 0 encodes the next state unless it is terminal; the
  required outputs are present) — or the spend exhibits a collision: the
  instance's named `Collision` for the revealed leaf and items, or a
  commitment collision of the Taproot tree (a second internal key and root
  for the output key, or a tagged-hash collision between the control
  block's Merkle walk and the tree).

  **Completeness** (`Compiled.completeness`). For every label in the tree,
  every state encoded by the spent coin and every argument: if the
  transaction's outputs realise the transition and the instance's
  `Authorised` condition holds, then the instance's witness builder returns
  stack items whose witness (items, the leaf script, its generated control
  block) the extended rule accepts on the coin's scriptPubKey with an empty
  scriptSig, returning the transition's log — provided the output key is
  true as a stack element (an output key that reads as zero makes the coin
  unspendable under Bitcoin Core's rule).

  Checked claims:
  * `Compiled.refinement`, `Compiled.completeness`.
  * `Compiled.mem_xLogs`: a passing input's log is among the transaction's
    logs.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

namespace Compiled

variable {ops : ExtOpcodes} {M : Machine} (C : Compiled ops M)

/-- The spend of a coin of state `s` with a witness is a transition of the
machine: the witness reveals the leaf of a label in the tree with stack
items, and some argument makes the label's guard true for their offer while
the transaction's outputs realise it. -/
def Transition (s : M.State) (ctx : SpendContext) (witness : List (List UInt8)) : Prop :=
  ∃ ℓ ∈ C.tree.leaves, ∃ stack control,
    Taproot.stripAnnex witness = stack.reverse ++ [(C.leaf ℓ).script, control] ∧
    ∃ a, M.Guard ℓ s a (spendOffer (C.leaf ℓ).script ctx (Taproot.annex? witness) stack) ∧
      M.Realises C.merkleRoot ℓ s a ctx.tx.body.outputs.val

/-- The collisions a spend of a coin of state `s` can exhibit: the
instance's named collision for the revealed leaf and stack items, or a
commitment collision of the state's Taproot output at the revealed script
and control block. -/
def SpendCollision (s : M.State) (ctx : SpendContext) (witness : List (List UInt8)) : Prop :=
  (∃ ℓ ∈ C.tree.leaves, ∃ stack control,
    Taproot.stripAnnex witness = stack.reverse ++ [(C.leaf ℓ).script, control] ∧
    C.Collision ℓ s ctx stack) ∨
  ∃ internalKey, tweakEmbedData numsKey (M.commit s) = some internalKey ∧
    ∃ (control script : List UInt8) (stack : List (List UInt8)),
      Taproot.stripAnnex witness = stack.reverse ++ [script, control] ∧
      (C.output internalKey).CommitmentCollision control script

/-- A passing input's log is among the logs of the transaction's inputs. -/
theorem mem_xLogs {flags : Flags} {coins : List Coin} {tx : Tx} {i : Nat}
    {log : List CcvEvent} (hi : i < tx.body.inputs.val.length)
    (h : xScriptCheck flags ops coins i tx = some log) : log ∈ xLogs flags ops coins tx := by
  simp only [xLogs, List.mem_map, List.mem_range]
  exact ⟨i, hi, by rw [h]; rfl⟩

/-- **Refinement.** A spend of a coin encoding a state, in a transaction
passing the extended transaction check, with no key-path spend, is a
guarded transition of the machine whose outputs realise it, or exhibits a
named collision. -/
theorem refinement {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hpre : ∀ ℓ ∈ C.tree.leaves, (C.leaf ℓ).Pre flags)
    {coins : List Coin} {tx : Tx} {i : Nat} {coin : Coin} {s : M.State}
    (hlen : coins.length = tx.body.inputs.val.length) (hcoin : coins[i]? = some coin)
    (henc : M.Encodes C.merkleRoot coin.output s) (hok : xTxCheck flags ops coins tx = true)
    (hkey : NoKeyPathSpend ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i)
      (coin.output.scriptPubKey.code.val.drop 2)) :
    C.Transition s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) ∨
      C.SpendCollision s ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) := by
  have hi : i < tx.body.inputs.val.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hcoin).1
  obtain ⟨hall, hccv⟩ := (xTxCheck_eq_true_iff flags ops coins tx).mp hok
  obtain ⟨log, hlog⟩ := hall i hi
  obtain ⟨ik, odd, q, hik, hspk, hq, hcomp⟩ := C.encodes_compile henc
  obtain ⟨input, -, hv⟩ := xVerifyScript_of_xScriptCheck hcoin hlog
  rw [hspk] at hv
  obtain ⟨-, htrue, ht⟩ := XOutput.xVerifyScript_p2tr hwitness htaproot hq hv
  have hc := hcomp htrue
  have hkey' : NoKeyPathSpend ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) q := by
    rw [hspk] at hkey; exact hkey
  have hpre' : ∀ leaf ∈ (C.output ik).leaves, leaf.Pre flags := by
    intro leaf hl
    rw [leaves_output, List.mem_map] at hl
    obtain ⟨ℓ, hℓ, rfl⟩ := hl
    exact hpre ℓ hℓ
  rcases XOutput.scriptPath_of_accepted hc hpre' hkey' ht with
    ⟨leaf, path, stack, hm, hs, hacc⟩ | ⟨control, script, stack, hs, hcol⟩
  · rw [paths_output, List.mem_map] at hm
    obtain ⟨⟨ℓ, p⟩, hp, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hℓ : ℓ ∈ C.tree.leaves := TapTree.mem_leaves_of_mem_paths _ hp
    rw [merkleRoot_output] at hacc
    have hspent : (coins.map Coin.output)[i]? = some coin.output := by
      simp [hcoin]
    rcases C.refines ℓ hℓ s flags _ _ _ ik stack log coin.output (hpre ℓ hℓ) hspent henc hik
      hacc ⟨_, mem_xLogs hi hlog, hccv⟩ with ⟨a, hg, hr⟩ | hcol
    · exact .inl ⟨ℓ, hℓ, stack, _, hs, a, hg, hr⟩
    · exact .inr (.inl ⟨ℓ, hℓ, stack, _, hs, hcol⟩)
  · exact .inr (.inr ⟨ik, hik, control, script, stack, hs, hcol⟩)

private theorem weightOf_le_of_append {stack : List (List UInt8)} {s c : List UInt8} :
    (weightOf stack : Int) ≤ witnessSerializedSize (stack.reverse ++ [s, c]) + 50 := by
  have h₁ := weightOf_le_witnessSerializedSize (stack.reverse ++ [s, c])
  have h₂ : weightOf stack ≤ weightOf (stack.reverse ++ [s, c]) := by
    rw [weightOf_append, weightOf_reverse]; omega
  omega

/-- **Completeness.** For a label in the tree, a state encoded by the spent
coin and an argument: if the transaction's outputs realise the transition
and the instance's authorisation condition holds, the witness builder
returns stack items, and the witness of those items, the label's leaf
script and its generated control block is accepted by the extended spend
rule on the coin's scriptPubKey (empty scriptSig) with the transition's
log, provided the output key is true as a stack element and WITNESS and
TAPROOT are active. -/
theorem completeness {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {ℓ : M.Label} (hℓ : ℓ ∈ C.tree.leaves)
    (hpre : (C.leaf ℓ).Pre flags) {s : M.State} {a : M.Arg ℓ} {ctx : SpendContext}
    {signer : Signer} {coin : TxOut} (hcoin : ctx.spentOutputs[ctx.index]? = some coin)
    (henc : M.Encodes C.merkleRoot coin s)
    (htrue : castToBool (coin.scriptPubKey.code.val.drop 2) = true)
    (hreal : M.Realises C.merkleRoot ℓ s a ctx.tx.body.outputs.val)
    (hauth : C.Authorised ℓ s a ctx signer) :
    ∃ internalKey odd path stack, tweakEmbedData numsKey (M.commit s) = some internalKey ∧
      (ℓ, path) ∈ C.tree.paths (fun ℓ => (C.leaf ℓ).key) ∧
      C.witness ℓ s a ctx signer = some stack ∧
      xVerifyScript ops flags ctx [] coin.scriptPubKey.code.val
        (stack.reverse ++ [(C.leaf ℓ).script, (C.output internalKey).control odd path]) =
        .ok (C.log ℓ s a ctx) := by
  obtain ⟨ik, odd, q, hik, hspk, hq, hcomp⟩ := C.encodes_compile henc
  have htq : castToBool q = true := by
    rw [hspk] at htrue; simpa [TapOutput.scriptPubKey] using htrue
  have hc := hcomp htq
  obtain ⟨stack, hw, hacc⟩ := C.complete ℓ hℓ s a flags ctx signer ik coin hpre hcoin henc hik
    hreal hauth
  obtain ⟨path, hp⟩ := TapTree.exists_mem_paths_of_mem_leaves (fun ℓ => (C.leaf ℓ).key) hℓ
  refine ⟨ik, odd, path, stack, hik, hp, hw, ?_⟩
  have hm : (C.leaf ℓ, path) ∈ (C.output ik).paths := by
    rw [paths_output, List.mem_map]; exact ⟨(ℓ, path), hp, rfl⟩
  set witness := stack.reverse ++ [(C.leaf ℓ).script, (C.output ik).control odd path]
  have hannex : Taproot.annex? witness = none :=
    TapOutput.annex?_eq_none_of_getLast (last := (C.output ik).control odd path) (by simp [witness])
      (TapOutput.controlBlock_head_ne_annexTag (by decide) _ _ _)
  have hstrip : Taproot.stripAnnex witness = witness :=
    Taproot.stripAnnex_of_annex?_eq_none hannex
  obtain ⟨hside, hacc'⟩ := hacc (witnessSerializedSize witness + 50) weightOf_le_of_append
  rw [hspk, TapOutput.scriptPubKey,
    XOutput.xVerifyScript_eq_xVerifyTaproot hwitness htaproot ctx hq htq]
  refine XOutput.accepted_of_scriptPath hc hm hstrip hpre ?_ ?_
  · rw [hannex, merkleRoot_output]; exact hside
  · rw [hannex, merkleRoot_output]; exact hacc'

end Compiled

end LeanScript
