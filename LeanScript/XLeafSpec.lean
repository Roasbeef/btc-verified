import LeanScript.TaprootRun
import LeanScript.CondLeaf
import BtcLean.Script.Ext

/-!
  # Leaves under the extended rule set

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`). This module connects layer (b) to that
  separate rule set.

  `xVerifyTaproot ops` (the Taproot spend rule with tapscript leaves run by
  the extended interpreter) is an instance of the parameterised rule
  `verifyTaprootRun` (`xVerifyTaproot_eq_verifyTaprootRun`, by `rfl`): the
  key path, annex removal and commitment check are the stock ones; a
  revealed `0xc0` leaf runs `xExecuteWitnessScript` with the input's view
  carrying the control block's internal key and the Merkle root it proves,
  and returns the input's log of `OP_CHECKCONTRACTVERIFY` checks
  (`xRun`); other leaf versions succeed with an empty log; the key path
  succeeds with an empty log (`liftSpend`).

  An `XLeafSpec ops` is a tapscript leaf for that rule: its script, and an
  acceptance predicate `Accepts flags ctx annex weight internalKey
  merkleRoot stack log` relating the spend, the input's internal key and
  Merkle root, the stack items (top first) and the log, with `sound` (an
  accepting run returns a log the predicate accepts, under the flag
  precondition `Pre`) and `complete` (under `Pre` and the side condition
  `Side`, an accepted log is what the run returns). Program leaves (whole
  scripts proved against the extended interpreter, as layertree's are)
  are built directly.

  For the commitment, an extended leaf is only its leaf version (`0xc0`)
  and script: `XLeafSpec.toRaw` is the stock raw leaf with the same bytes,
  so the tree layer's commitment theorems apply to extended outputs
  unchanged (`XOutput.lean`).

  Checked claims:
  * `xVerifyTaproot_eq_verifyTaprootRun`: the extended Taproot rule is the
    parameterised rule with `liftSpend` and `xRun`.
  * `liftSpend_eq_ok_iff`: a lifted consensus verdict returns a log exactly
    when it is success, and then the empty log.
  * `xRun_of_tapscript`: on a tapscript control block, `xRun` is the leaf's
    extended run under the block's internal key and Merkle root.
  * `key_toRaw`: the raw image of an extended leaf commits to the same
    leaf version and script.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

/-- The extended leaf run: a tapscript (`0xc0`) leaf runs
`xExecuteWitnessScript` under the spend's checker for that leaf, with the
input's view carrying the control block's internal key and Merkle root;
every other leaf version succeeds with an empty log. -/
def xRun (ops : ExtOpcodes) : LeafRun ExtError (List CcvEvent) :=
  fun flags ctx annex weight cb script stack =>
    if cb.leafVersion = tapscriptLeafVersion then
      xExecuteWitnessScript ops (TxView.ofSpend ctx cb.internalKey (cb.merkleRoot script))
        flags .tapscript (ctx.signatureChecker annex (some (tapleafHash cb.leafVersion script)))
        weight script stack
    else .ok []

/-- The extended Taproot rule is the parameterised rule with the consensus
verdicts lifted to an empty log and the extended leaf run. -/
theorem xVerifyTaproot_eq_verifyTaprootRun (ops : ExtOpcodes) (flags : Flags)
    (ctx : SpendContext) (witness : List (List UInt8)) (program : List UInt8) :
    xVerifyTaproot ops flags ctx witness program =
      verifyTaprootRun liftSpend (xRun ops) flags ctx witness program := rfl

/-- A lifted consensus verdict returns a log exactly when it is success,
and then the log is empty. -/
theorem liftSpend_eq_ok_iff (r : Except SpendError Unit) (log : List CcvEvent) :
    liftSpend r = .ok log ↔ r = .ok () ∧ log = [] := by
  cases r <;> simp [liftSpend, eq_comm]

/-- The extended run of a tapscript leaf on stack items (top first), under
the input's internal key and Merkle root. -/
def xLeafRun (ops : ExtOpcodes) (flags : Flags) (ctx : SpendContext)
    (annex : Option (List UInt8)) (weight : Int) (internalKey merkleRoot script : List UInt8)
    (stack : List (List UInt8)) : Except ExtError (List CcvEvent) :=
  xExecuteWitnessScript ops (TxView.ofSpend ctx internalKey merkleRoot) flags .tapscript
    (ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion script))) weight script
    stack

/-- On a control block of leaf version `0xc0`, the extended leaf run is the
leaf's extended run under the block's internal key and the Merkle root it
proves. -/
theorem xRun_of_tapscript (ops : ExtOpcodes) {cb : Taproot.ControlBlock}
    (hv : cb.leafVersion = tapscriptLeafVersion) (flags : Flags) (ctx : SpendContext)
    (annex : Option (List UInt8)) (weight : Int) (script : List UInt8)
    (stack : List (List UInt8)) :
    xRun ops flags ctx annex weight cb script stack =
      xLeafRun ops flags ctx annex weight cb.internalKey (cb.merkleRoot script) script stack := by
  simp [xRun, xLeafRun, hv]

/-- A tapscript leaf of the extended rule set, with its meaning and
proofs. -/
structure XLeafSpec (ops : ExtOpcodes) where
  /-- The leaf script bytes (leaf version `0xc0`). -/
  script : List UInt8
  /-- The flags the leaf's proofs need. -/
  Pre : Flags → Prop
  /-- The meaning of a revealed leaf: flags, spend, annex, validation weight,
  the input's internal key and Merkle root, the stack items (top first) and
  the log of checks the run returns. -/
  Accepts : Flags → SpendContext → Option (List UInt8) → Int → List UInt8 → List UInt8 →
    List (List UInt8) → List CcvEvent → Prop
  /-- The resource side condition under which the meaning suffices for
  acceptance. -/
  Side : Flags → SpendContext → Option (List UInt8) → Int → List UInt8 → List UInt8 →
    List (List UInt8) → Prop
  /-- An accepting run satisfies the meaning, with the log it returns. -/
  sound : ∀ {flags ctx annex weight internalKey merkleRoot stack log}, Pre flags →
    xLeafRun ops flags ctx annex weight internalKey merkleRoot script stack = .ok log →
    Accepts flags ctx annex weight internalKey merkleRoot stack log
  /-- The meaning, with the side condition, makes the run return the log. -/
  complete : ∀ {flags ctx annex weight internalKey merkleRoot stack log}, Pre flags →
    Side flags ctx annex weight internalKey merkleRoot stack →
    Accepts flags ctx annex weight internalKey merkleRoot stack log →
    xLeafRun ops flags ctx annex weight internalKey merkleRoot script stack = .ok log

namespace XLeafSpec

variable {ops : ExtOpcodes}

/-- The leaf version and script an extended leaf is committed as. -/
def key (leaf : XLeafSpec ops) : UInt8 × List UInt8 := (tapscriptLeafVersion, leaf.script)

/-- The stock raw leaf with an extended leaf's bytes: what the commitment
layer sees. -/
def toRaw (leaf : XLeafSpec ops) : LeafSpec stockExec :=
  LeafSpec.raw tapscriptLeafVersion leaf.script LeafSpec.validLeafVersion_tapscript

/-- The raw image of an extended leaf commits to the same leaf version and
script. -/
@[simp] theorem key_toRaw (leaf : XLeafSpec ops) : leaf.toRaw.key = leaf.key := rfl

/-- The raw image of an extended leaf has its script. -/
@[simp] theorem script_toRaw (leaf : XLeafSpec ops) : leaf.toRaw.script = leaf.script := rfl

/-- The raw image of an extended leaf has leaf version `0xc0`. -/
@[simp] theorem version_toRaw (leaf : XLeafSpec ops) :
    leaf.toRaw.version = tapscriptLeafVersion := rfl

end XLeafSpec

end LeanScript
