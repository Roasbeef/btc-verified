import BtcLean.Script.OpSuccess
import BtcLean.Script.Ext.ExtOpcodes

/-!
  # The `OP_SUCCESSx` pre-scan with enabled opcodes

  BIP342's pre-scan (`OpSuccessScan.scan`) stops at the first
  `OP_SUCCESSx` byte. Once a proposal redefines an `OP_SUCCESSx` byte, that
  byte is no longer an `OP_SUCCESSx`: `xscan` is the same scan with the
  enabled bytes removed from the set (`scanWith`, the scan for an arbitrary
  stopping predicate).

  Checked claims:
  * `scanWith_isOpSuccess`: with BIP342's set, `scanWith` is
    `OpSuccessScan.scan`.
  * `xscan_none`: with the empty table, `xscan` is `OpSuccessScan.scan`.
-/

namespace BtcLean.Script.Ext

/-- Read whole tokens until a byte satisfying `stop`, a decoding failure, or
the end of the script. -/
def scanWith (stop : UInt8 → Bool) : (bytes : List UInt8) → OpSuccessScan
  | [] => .exhausted
  | op :: tail =>
    if stop op then .found
    else
      match _h : Token.read op tail with
      | Option.none => .malformed
      | some (_, rest) => scanWith stop rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- Whether a byte is an `OP_SUCCESSx` byte that the table leaves undefined. -/
def stillOpSuccess (ops : ExtOpcodes) (byte : UInt8) : Bool :=
  isOpSuccess byte && !ops.enabled byte

/-- The BIP342 pre-scan with the table's enabled bytes no longer counting as
`OP_SUCCESSx`. -/
def xscan (ops : ExtOpcodes) (script : List UInt8) : OpSuccessScan :=
  scanWith (stillOpSuccess ops) script

private theorem scanWith_cons (stop : UInt8 → Bool) (op : UInt8) (tail : List UInt8) :
    scanWith stop (op :: tail) = if stop op then .found else
      match Token.read op tail with
      | Option.none => .malformed
      | some (_, rest) => scanWith stop rest := by
  rw [scanWith]
  split
  · rfl
  · split <;> simp_all

private theorem scan_cons' (op : UInt8) (tail : List UInt8) :
    OpSuccessScan.scan (op :: tail) = if isOpSuccess op then .found else
      match Token.read op tail with
      | Option.none => .malformed
      | some (_, rest) => OpSuccessScan.scan rest := by
  rw [OpSuccessScan.scan]
  split
  · rfl
  · split <;> simp_all

/-- With BIP342's `OP_SUCCESSx` set, `scanWith` is the consensus pre-scan. -/
theorem scanWith_isOpSuccess (bytes : List UInt8) :
    scanWith isOpSuccess bytes = OpSuccessScan.scan bytes := by
  induction bytes using OpSuccessScan.scan.induct with
  | case1 => simp [scanWith, OpSuccessScan.scan]
  | case2 op tail hit => simp [scanWith_cons, scan_cons', hit]
  | case3 op tail miss truncated => simp [scanWith_cons, scan_cons', miss, truncated]
  | case4 op tail miss t rest decoded ih => simp [scanWith_cons, scan_cons', miss, decoded, ih]

/-- With the empty table, the extended pre-scan is the consensus pre-scan. -/
theorem xscan_none (script : List UInt8) : xscan ExtOpcodes.none script =
    OpSuccessScan.scan script := by
  have : stillOpSuccess ExtOpcodes.none = isOpSuccess := by
    funext b; simp [stillOpSuccess, ExtOpcodes.enabled]
  rw [xscan, this, scanWith_isOpSuccess]

end BtcLean.Script.Ext
