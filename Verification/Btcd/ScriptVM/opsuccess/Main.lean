import BtcVerified.Script.OpSuccess
import Lean.Data.Json

/-!
  # OP_SUCCESS differential check input

  The Go fixture supplies scripts and results observed from its pinned
  btcd implementation. Evaluate the actual Lean scanner on each script.
-/

open BtcVerified.Script

private structure Comparison where
  name : String
  script : List Nat
  expected : String
  deriving Lean.FromJson

/-- Read btcd comparisons from standard input and fail on the first mismatch. -/
def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let checks : List Comparison ←
    match (Lean.Json.parse input >>= Lean.fromJson? : Except String (List Comparison)) with
    | .ok cases => pure cases
    | .error message => throw (IO.userError message)
  let mut found := 0
  let mut exhausted := 0
  let mut malformed := 0
  for check in checks do
    let actual := match OpSuccessScan.scan (check.script.map UInt8.ofNat) with
      | .found => "found"
      | .exhausted => "exhausted"
      | .malformed => "malformed"
    unless actual == check.expected do
      throw <| IO.userError s!"{check.name} {check.script}: Lean {actual}, btcd {check.expected}"
    match actual with
    | "found" => found := found + 1
    | "exhausted" => exhausted := exhausted + 1
    | _ => malformed := malformed + 1
  IO.println s!"{checks.length} Lean/btcd cases matched ({found} found, {exhausted} exhausted, {malformed} malformed)."
