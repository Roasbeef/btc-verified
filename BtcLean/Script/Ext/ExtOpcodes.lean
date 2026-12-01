import BtcLean.Script.OpSuccess
import BtcLean.Script.Interpreter.SigVersion
import BtcLean.Script.Ext.ExtOp

/-!
  # The opcode table of the extension

  Which byte, if any, each proposed opcode occupies is a parameter: the
  proposals disagree on numbering (BIP 443 claims `0xbb`, which a draft
  for elliptic-curve opcodes also claims; the `OP_TX` draft claims `0xbd`),
  and every Taproot commitment to a script changes with the bytes. Three
  tables are provided:

  * `ExtOpcodes.layertree`: the bytes layertree's simulator and Go code use
    (`tools/script_sim.py`, `script/asm.go`): `OP_CAT = 0x7e`,
    `OP_TX = 0xbf`, `OP_CHECKSIGFROMSTACK = 0xcc`,
    `OP_CHECKCONTRACTVERIFY = 0xc1`, so its golden scripts load unchanged;
  * `ExtOpcodes.bip`: the bytes the proposals themselves assign: `0x7e`
    (BIP 347), `0xbd` (`OP_TX` draft), `0xcc` (BIP 348), `0xbb` (BIP 443);
  * `ExtOpcodes.none`: nothing enabled; the extended rule is then the
    consensus rule (`Ext.Properties`).

  A table only ever redefines `OP_SUCCESSx` bytes: `classify` ignores an
  entry naming any other byte, so no table can change the meaning of an
  opcode the consensus rule defines. When two entries name the same byte,
  the first in the order `cat`, `tx`, `csfs`, `ccv` wins. The extension
  applies only to tapscript (`active`).

  Checked claims:
  * `classify_none`: the empty table enables nothing.
  * `isOpSuccess_of_classify`: an enabled byte is an `OP_SUCCESSx` byte.
  * `layertree_classify`, `bip_classify`: the two tables enable exactly the
    bytes they list.
-/

namespace BtcLean.Script.Ext

/-- The byte each proposed opcode occupies, or `none` when it is not
enabled. -/
structure ExtOpcodes where
  /-- The byte of `OP_CAT`. -/
  cat : Option UInt8
  /-- The byte of `OP_TX`. -/
  tx : Option UInt8
  /-- The byte of `OP_CHECKSIGFROMSTACK`. -/
  csfs : Option UInt8
  /-- The byte of `OP_CHECKCONTRACTVERIFY`. -/
  ccv : Option UInt8
  deriving DecidableEq, Repr

namespace ExtOpcodes

/-- The table enabling nothing. -/
def none : ExtOpcodes := ⟨Option.none, Option.none, Option.none, Option.none⟩

/-- The bytes layertree's simulator (`tools/script_sim.py:40-58`) and Go
assembler (`script/asm.go:45-52`) use. -/
def layertree : ExtOpcodes := ⟨some 0x7e, some 0xbf, some 0xcc, some 0xc1⟩

/-- The bytes the proposals assign: BIP 347 `0x7e`, the `OP_TX` draft
`0xbd`, BIP 348 `0xcc`, BIP 443 `0xbb`. -/
def bip : ExtOpcodes := ⟨some 0x7e, some 0xbd, some 0xcc, some 0xbb⟩

/-- The proposed opcode a byte means under the table: `none` unless the
byte is an `OP_SUCCESSx` byte the table lists. -/
def classify (ops : ExtOpcodes) (byte : UInt8) : Option ExtOp :=
  if isOpSuccess byte then
    if ops.cat = some byte then some .cat
    else if ops.tx = some byte then some .tx
    else if ops.csfs = some byte then some .csfs
    else if ops.ccv = some byte then some .ccv
    else Option.none
  else Option.none

/-- Whether the table enables the byte. -/
def enabled (ops : ExtOpcodes) (byte : UInt8) : Bool := (ops.classify byte).isSome

/-- The proposed opcode a byte means when executed under a signature
version: the extension applies to tapscript only. -/
def active (ops : ExtOpcodes) (sigVersion : SigVersion) (byte : UInt8) : Option ExtOp :=
  if sigVersion = .tapscript then ops.classify byte else Option.none

/-- The empty table classifies no byte. -/
@[simp] theorem classify_none (byte : UInt8) : ExtOpcodes.none.classify byte = Option.none := by
  simp [classify, ExtOpcodes.none]

/-- Under the empty table no byte is active. -/
@[simp] theorem active_none (sigVersion : SigVersion) (byte : UInt8) :
    ExtOpcodes.none.active sigVersion byte = Option.none := by
  simp [active]

/-- A byte the table classifies is an `OP_SUCCESSx` byte. -/
theorem isOpSuccess_of_classify {ops : ExtOpcodes} {byte : UInt8} {op : ExtOp}
    (h : ops.classify byte = some op) : isOpSuccess byte = true := by
  unfold classify at h
  split at h
  · assumption
  · cases h

/-- A byte that is not an `OP_SUCCESSx` byte is not classified. -/
theorem classify_of_not_isOpSuccess (ops : ExtOpcodes) {byte : UInt8}
    (h : isOpSuccess byte = false) : ops.classify byte = Option.none := by
  simp [classify, h]

/-- An active byte is an `OP_SUCCESSx` byte, under tapscript. -/
theorem active_eq_some {ops : ExtOpcodes} {sigVersion : SigVersion} {byte : UInt8}
    {op : ExtOp} (h : ops.active sigVersion byte = some op) :
    sigVersion = .tapscript ∧ ops.classify byte = some op := by
  unfold active at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- A byte that is not an `OP_SUCCESSx` byte is never active. -/
theorem active_of_not_isOpSuccess (ops : ExtOpcodes) (sigVersion : SigVersion) {byte : UInt8}
    (h : isOpSuccess byte = false) : ops.active sigVersion byte = Option.none := by
  simp [active, classify_of_not_isOpSuccess ops h]

private theorem layertree_table : ∀ n < 256, layertree.classify (UInt8.ofNat n) =
    if n = 0x7e then some .cat else if n = 0xbf then some .tx
    else if n = 0xcc then some .csfs else if n = 0xc1 then some .ccv else Option.none := by
  decide +kernel

private theorem bip_table : ∀ n < 256, bip.classify (UInt8.ofNat n) =
    if n = 0x7e then some .cat else if n = 0xbd then some .tx
    else if n = 0xcc then some .csfs else if n = 0xbb then some .ccv else Option.none := by
  decide +kernel

/-- The layertree table enables exactly `0x7e` (`OP_CAT`), `0xbf`
(`OP_TX`), `0xcc` (`OP_CHECKSIGFROMSTACK`) and `0xc1`
(`OP_CHECKCONTRACTVERIFY`). -/
theorem layertree_classify (byte : UInt8) : layertree.classify byte =
    if byte = 0x7e then some .cat else if byte = 0xbf then some .tx
    else if byte = 0xcc then some .csfs else if byte = 0xc1 then some .ccv
    else Option.none := by
  have h := layertree_table byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat] at h
  rw [h]
  simp only [← UInt8.toNat_inj]
  rfl

/-- The BIP table enables exactly `0x7e` (`OP_CAT`), `0xbd` (`OP_TX`),
`0xcc` (`OP_CHECKSIGFROMSTACK`) and `0xbb` (`OP_CHECKCONTRACTVERIFY`). -/
theorem bip_classify (byte : UInt8) : bip.classify byte =
    if byte = 0x7e then some .cat else if byte = 0xbd then some .tx
    else if byte = 0xcc then some .csfs else if byte = 0xbb then some .ccv
    else Option.none := by
  have h := bip_table byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat] at h
  rw [h]
  simp only [← UInt8.toNat_inj]
  rfl

end ExtOpcodes

end BtcLean.Script.Ext
