import BtcVerified.Script.Token
import Mathlib.Logic.Relation

/-!
  # The BIP342 OP_SUCCESSx scan

  BIP342 decodes a base-version tapscript one opcode at a time, before script
  execution. A decoded OP_SUCCESSx ends the scan immediately. A truncated push
  encountered first fails the scan. A script that parses to its end proceeds
  to the later validation rules.

  In btcd's txscript/v2 v2.0.0, `ScriptHasOpSuccess` (script.go:551) returns
  false on both exhaustion and truncation. For a base-version leaf with no hit,
  `verifyWitnessProgram` calls `checkScriptParses` (engine.go:784) to catch the
  latter. The rule below covers scanning the script bytes.

  Checked claims:
  * Every OP_SUCCESSx decodes in one byte, for any suffix.
  * Each outcome occurs exactly when the scanner can pass a prefix of whole
    ordinary tokens and reach the corresponding stopping condition.
-/

namespace BtcVerified.Script

/-- Membership in the opcode set listed in BIP342, specification step 2. -/
def isOpSuccess (op : UInt8) : Bool :=
  let n := op.toNat
  decide (n = 80 ∨ n = 98 ∨ (126 ≤ n ∧ n ≤ 129) ∨ (131 ≤ n ∧ n ≤ 134) ∨
    (137 ≤ n ∧ n ≤ 138) ∨ (141 ≤ n ∧ n ≤ 142) ∨ (149 ≤ n ∧ n ≤ 153) ∨
    (187 ≤ n ∧ n ≤ 254))

/-- Each OP_SUCCESSx consumes one byte and leaves all following bytes untouched. -/
theorem read_of_isOpSuccess {op : UInt8} (h : isOpSuccess op = true) (tail : List UInt8) :
    Token.read op tail = some (⟨op, []⟩, tail) := by
  simp [isOpSuccess] at h
  have hmin : 80 ≤ op.toNat := by omega
  have hpush : ¬ op.toNat ≤ 75 := by omega
  have hfield : Token.lengthFieldSize op = 0 := by
    have outside (x : UInt8) (hx : x.toNat < 80) : op ≠ x := by
      rintro rfl
      omega
    simp [Token.lengthFieldSize, outside 0x4c (by decide), outside 0x4d (by decide),
      outside 0x4e (by decide)]
  have field : Serialize.decodeBitVecLE (Token.lengthFieldSize op) tail = some (0, tail) := by
    rw [hfield]
    rfl
  simp [Token.read, field, Token.directPushLength, hpush]

/-- The outcome of decoding for OP_SUCCESSx before tapscript execution. -/
inductive OpSuccessScan where
  /-- An OP_SUCCESSx was reached at an opcode boundary. -/
  | found
  /-- The script parsed completely without an OP_SUCCESSx. -/
  | exhausted
  /-- A push was truncated before any OP_SUCCESSx was reached. -/
  | malformed
  deriving DecidableEq, Repr

namespace OpSuccessScan

/-- Read whole tokens until an OP_SUCCESSx, a decoding failure, or the end of the script. -/
def scan : (bytes : List UInt8) → OpSuccessScan
  | [] => .exhausted
  | op :: tail =>
    if isOpSuccess op then .found
    else
      match _h : Token.read op tail with
      | none => .malformed
      | some (_, rest) => scan rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

private theorem scan_cons (op : UInt8) (tail : List UInt8) :
    scan (op :: tail) = if isOpSuccess op then .found else
      match Token.read op tail with
      | none => .malformed
      | some (_, rest) => scan rest := by
  rw [scan]
  split
  · rfl
  · split <;> simp_all

/-- One whole, successfully decoded token with an opcode outside the OP_SUCCESSx set
separates the two script suffixes. -/
def PassesToken : List UInt8 → List UInt8 → Prop
  | [], _ => False
  | op :: tail, rest => isOpSuccess op = false ∧ ∃ t, Token.read op tail = some (t, rest)

/-- The remaining bytes begin with OP_SUCCESSx, are exhausted, or start with a
truncated token, respectively. -/
def StopsAt : OpSuccessScan → List UInt8 → Prop
  | .found, op :: _ => isOpSuccess op = true
  | .exhausted, [] => True
  | .malformed, op :: tail => Token.read op tail = none
  | _, _ => False

private theorem exists_stop (bytes : List UInt8) :
    ∃ suffix, Relation.ReflTransGen PassesToken bytes suffix ∧ (scan bytes).StopsAt suffix := by
  induction bytes using scan.induct with
  | case1 => exact ⟨[], .refl, by simp [scan, StopsAt]⟩
  | case2 op tail hit => exact ⟨op :: tail, .refl, by simp [scan_cons, hit, StopsAt]⟩
  | case3 op tail miss truncated =>
    exact ⟨op :: tail, .refl, by simp [scan_cons, miss, truncated, StopsAt]⟩
  | case4 op tail miss t rest decoded ih =>
    obtain ⟨suffix, path, stop⟩ := ih
    have step : PassesToken (op :: tail) rest := ⟨Bool.eq_false_iff.mpr miss, t, decoded⟩
    exact ⟨suffix, path.head step, by simpa [scan_cons, miss, decoded] using stop⟩

private theorem scan_eq_of_passesToken {before after : List UInt8}
    (step : PassesToken before after) : scan before = scan after := by
  cases before with
  | nil => exact False.elim step
  | cons op tail =>
    obtain ⟨ordinary, t, h⟩ := step
    simp [scan_cons, ordinary, h]

private theorem scan_eq_of_stopsAt {result : OpSuccessScan} {bytes : List UInt8}
    (h : result.StopsAt bytes) : scan bytes = result := by
  cases bytes with
  | nil => cases result <;> first | exact False.elim h | simp [scan]
  | cons op tail =>
    cases result with
    | found =>
      change isOpSuccess op = true at h
      simp [scan_cons, h]
    | exhausted => exact False.elim h
    | malformed =>
      change Token.read op tail = none at h
      have ordinary : isOpSuccess op = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        rw [read_of_isOpSuccess hit] at h
        contradiction
      simp [scan_cons, ordinary, h]

/-- Scanning gives an outcome exactly when some prefix of whole, ordinary tokens
leaves a suffix with that outcome's stopping condition. -/
theorem scan_eq_iff (bytes : List UInt8) (result : OpSuccessScan) :
    scan bytes = result ↔
      ∃ suffix, Relation.ReflTransGen PassesToken bytes suffix ∧ result.StopsAt suffix := by
  constructor
  · rintro rfl
    exact exists_stop bytes
  · rintro ⟨suffix, path, stop⟩
    have same : scan bytes = scan suffix := by
      clear stop
      induction path with
      | refl => rfl
      | tail _ step ih => exact ih.trans (scan_eq_of_passesToken step)
    exact same.trans (scan_eq_of_stopsAt stop)

/-- The scan finds OP_SUCCESSx exactly when a prefix of whole, ordinary tokens
is followed by an OP_SUCCESSx byte and an arbitrary suffix. -/
theorem scan_eq_found_iff (bytes : List UInt8) :
    scan bytes = .found ↔ ∃ op tail, Relation.ReflTransGen PassesToken bytes (op :: tail) ∧
      isOpSuccess op = true := by
  rw [scan_eq_iff]
  constructor
  · rintro ⟨suffix, path, stop⟩
    cases suffix with
    | nil => exact False.elim stop
    | cons op tail => exact ⟨op, tail, path, stop⟩
  · rintro ⟨op, tail, path, hit⟩
    exact ⟨op :: tail, path, hit⟩

end OpSuccessScan

end BtcVerified.Script
