import BtcLean.Script.SigOps.Count
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Signature operations of a P2SH redeem script

  BIP16 moved the script that does the signature checking into the scriptSig,
  so the scriptPubKey alone no longer shows it. Bitcoin Core counts it with
  `CScript::GetSigOpCount(const CScript& scriptSig)`
  (`src/script/script.cpp:183-205`, v28.0), called on the spent
  scriptPubKey:

  * a scriptPubKey that is not P2SH counts its own accurate count;
  * for a P2SH scriptPubKey the scriptSig is read token by token; a token
    that fails to read or an opcode above `OP_16` gives 0; otherwise the data
    of the last token (empty for `OP_0`, `OP_1NEGATE`, `OP_RESERVED` and
    `OP_1..OP_16`, which push no bytes from the script) is the redeem script,
    and the result is its accurate count.

  `pushOnlyLastData` is that scan. It fails exactly when `isPushOnly` (Core's
  `CScript::IsPushOnly`, `script.cpp:259-279`) rejects the script, which is
  why `CountWitnessSigOps` can use the same scan after its own push-only
  test.

  Checked claims:
  * `isPushOnly_eq_isSome`: the scan succeeds exactly on push-only scripts.
  * `payToScriptHashSigOpCount_of_not_isPayToScriptHash`: a scriptPubKey that
    is not P2SH counts its accurate count.
  * `payToScriptHashSigOpCount_of_lastData`: for a P2SH scriptPubKey and a
    push-only scriptSig whose last push is `redeemScript`, the count is the
    accurate count of `redeemScript`.
  * `payToScriptHashSigOpCount_of_not_isPushOnly`: for a P2SH scriptPubKey
    and a scriptSig that is not push-only, the count is 0.
-/

namespace BtcLean.Script

/-- The data of the last token of a push-only script, or `none` when a token
fails to read or has an opcode above `OP_16` (`script.cpp:190-201`). `last`
is the data of the token before, `[]` at the start. -/
def pushOnlyLastData : List UInt8 → List UInt8 → Option (List UInt8)
  | [], last => some last
  | op :: tail, _ =>
    match _h : Token.read op tail with
    | none => none
    | some (t, rest) => if op.toNat ≤ 0x60 then pushOnlyLastData rest t.data else none
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- `CScript::GetSigOpCount(const CScript& scriptSig)` on a spent
scriptPubKey (`script.cpp:183-205`). -/
def payToScriptHashSigOpCount (scriptPubKey scriptSig : List UInt8) : Nat :=
  if isPayToScriptHash scriptPubKey then
    match pushOnlyLastData scriptSig [] with
    | some redeemScript => sigOpCount true redeemScript
    | none => 0
  else sigOpCount true scriptPubKey

/-- The scan over a successfully read push token continues after it with that
token's data. -/
theorem pushOnlyLastData_of_read_some {op : UInt8} {tail rest last : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) (push : op.toNat ≤ 0x60) :
    pushOnlyLastData (op :: tail) last = pushOnlyLastData rest t.data := by
  rw [pushOnlyLastData]
  split <;> simp_all

private theorem pushOnlyLastData_cons (op : UInt8) (tail last : List UInt8) :
    pushOnlyLastData (op :: tail) last =
      match Token.read op tail with
      | none => none
      | some (t, rest) => if op.toNat ≤ 0x60 then pushOnlyLastData rest t.data else none := by
  rw [pushOnlyLastData]
  split <;> simp_all

private theorem isPushOnly_cons (op : UInt8) (tail : List UInt8) :
    isPushOnly (op :: tail) =
      match Token.read op tail with
      | none => false
      | some (_, rest) => decide (op.toNat ≤ 0x60) && isPushOnly rest := by
  rw [isPushOnly]
  split <;> simp_all

/-- The scan finds a last push exactly when the script is push-only
(`IsPushOnly`), whatever the data carried in. -/
theorem isPushOnly_eq_isSome (script last : List UInt8) :
    isPushOnly script = (pushOnlyLastData script last).isSome := by
  induction script using isPushOnly.induct generalizing last with
  | case1 => simp [isPushOnly, pushOnlyLastData]
  | case2 op tail h => simp [isPushOnly_cons, pushOnlyLastData_cons, h]
  | case3 op tail t rest h ih =>
    rw [isPushOnly_cons, pushOnlyLastData_cons, h]
    by_cases push : op.toNat ≤ 0x60
    · simp [push, ih t.data]
    · simp [push]

/-- A scriptPubKey that is not P2SH counts its own accurate count. -/
theorem payToScriptHashSigOpCount_of_not_isPayToScriptHash {scriptPubKey : List UInt8}
    (h : isPayToScriptHash scriptPubKey = false) (scriptSig : List UInt8) :
    payToScriptHashSigOpCount scriptPubKey scriptSig = sigOpCount true scriptPubKey := by
  simp [payToScriptHashSigOpCount, h]

/-- For a P2SH scriptPubKey, a push-only scriptSig whose last push is
`redeemScript` counts the accurate count of `redeemScript`. -/
theorem payToScriptHashSigOpCount_of_lastData {scriptPubKey scriptSig redeemScript : List UInt8}
    (h : isPayToScriptHash scriptPubKey = true)
    (last : pushOnlyLastData scriptSig [] = some redeemScript) :
    payToScriptHashSigOpCount scriptPubKey scriptSig = sigOpCount true redeemScript := by
  simp [payToScriptHashSigOpCount, h, last]

/-- For a P2SH scriptPubKey, a scriptSig that is not push-only counts 0. -/
theorem payToScriptHashSigOpCount_of_not_isPushOnly {scriptPubKey scriptSig : List UInt8}
    (h : isPayToScriptHash scriptPubKey = true) (notPush : isPushOnly scriptSig = false) :
    payToScriptHashSigOpCount scriptPubKey scriptSig = 0 := by
  rw [isPushOnly_eq_isSome scriptSig []] at notPush
  cases last : pushOnlyLastData scriptSig [] with
  | none => simp [payToScriptHashSigOpCount, h, last]
  | some _ => simp [last] at notPush

end BtcLean.Script
