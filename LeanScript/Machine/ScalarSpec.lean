import LeanScript.XSteps
import LeanScript.XLeafSpec

/-!
  # Scalar-state transitions as data

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`). The leaf uses the bytes of
  `ExtOpcodes.layertree` (`OP_TX = 0xbf`, `OP_CHECKCONTRACTVERIFY = 0xc1`).

  A `ScalarSpec` is the clause list of one transition of a machine whose
  state is a count and an amount, written as data so that the compiler
  (`tokens`) and the meaning (`Accepts`) are both functions of it:

  * `requires sig key`: a signature by `key` (`<key> OP_CHECKSIGVERIFY`);
  * `requires after t`, optionally: the transaction's lock time is at least
    `t` (`<t> OP_CHECKLOCKTIMEVERIFY OP_DROP`, after the amounts);
  * the state read from the spent coin: the witness's data `x` is checked
    against the input with `OP_CHECKCONTRACTVERIFY` and read as a script
    number of at most four bytes;
  * `next` adds `step` to the count: output 0 is checked to commit to
    `x + step` (`<step> OP_ADD` and `OP_CHECKCONTRACTVERIFY` in default
    mode, which assigns the input's amount to output 0);
  * `value` is preserved: output 0's amount equals the input's (`OP_TX`).

  The leaf script is

  ```
  <key> OP_CHECKSIGVERIFY
  OP_DUP -1 0 -1 -1 OP_CHECKCONTRACTVERIFY       -- the input is ccvSpk(x, m)
  <step> OP_ADD 0 0 -1 0 OP_CHECKCONTRACTVERIFY  -- output 0 is ccvSpk(x+step, m)
  0x010800 OP_TX 0 0x4300 OP_TX OP_DROP          -- the two amounts
  OP_EQUAL                                       -- without a lock time
  OP_EQUALVERIFY <t> OP_CHECKLOCKTIMEVERIFY OP_DROP OP_1  -- with lock time t
  ```

  with witness `[sig, x]` (top first). The counter of
  `Machine/Examples/CounterLeaf.lean` is the clause list with step 1 and no
  lock time; it uses `OP_1ADD` where this compiler emits `OP_1 OP_ADD`.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

/-- One transition of a scalar-state machine, as its clauses. -/
structure ScalarSpec where
  /-- The key whose signature the transition requires. -/
  key : List UInt8
  /-- The absolute lock time the transaction must reach, if any. -/
  lock : Option Nat
  /-- What the transition adds to the committed number. -/
  step : Nat

namespace ScalarSpec

/-- The clauses are in range: a 32-byte key, and a step and lock time below
`2 ^ 31`. -/
def WellFormed (sp : ScalarSpec) : Prop :=
  sp.key.length = 32 ∧ sp.step < 2 ^ 31 ∧ ∀ t, sp.lock = some t → t < 2 ^ 31

/-- The tokens checking the signature, the input, the next commitment and
the amounts, up to the comparison of the two amounts. -/
def bodyTokens (sp : ScalarSpec) : List Token :=
  [pushToken sp.key, opToken 0xad,
   opToken 0x76, opToken 0x4f, opToken 0x00, opToken 0x4f, opToken 0x4f, opToken 0xc1,
   pushNum sp.step, opToken 0x93,
   opToken 0x00, opToken 0x00, opToken 0x4f, opToken 0x00, opToken 0xc1,
   pushToken [0x00, 0x08, 0x01], opToken 0xbf,
   opToken 0x00, pushToken [0x00, 0x43], opToken 0xbf, opToken 0x75]

/-- The last tokens: the amount comparison, and the lock-time check if
any. -/
def tailTokens : Option Nat → List Token
  | none => [opToken 0x87]
  | some t => [opToken 0x88, pushNum t, opToken 0xb1, opToken 0x75, opToken 0x51]

/-- The compiled tokens of a transition. -/
def tokens (sp : ScalarSpec) : List Token := sp.bodyTokens ++ tailTokens sp.lock

/-- The compiled leaf script of a transition. -/
def script (sp : ScalarSpec) : List UInt8 := encodeTokens sp.tokens

/-- The log of a transition's spend: the input check of the current input
and the default check assigning the input's amount to output 0. -/
def log (ctx : SpendContext) : List CcvEvent :=
  [⟨.checkInput, ctx.index, 0⟩, ⟨.default, 0, ctx.amount⟩]

/-- The meaning of the compiled leaf: the stack is a signature and the
data `x`; the signature verifies for the key; the lock time holds; `x`
reads as a number `n` of at most four bytes; the spent output is
`ccvSpk x m` and output 0 is `ccvSpk (n + step) m` for the input's Merkle
root `m`; output 0's amount is the input's; and the log is the two
checks. -/
def Accepts (sp : ScalarSpec) (ctx : SpendContext) (annex : Option (List UInt8))
    (weight : Int) (merkleRoot : List UInt8) (stack : List (List UInt8))
    (log : List CcvEvent) : Prop :=
  ∃ sig x n coin out,
    stack = [sig, x] ∧ sig ≠ [] ∧ sig.length ≤ 520 ∧ x.length ≤ 520 ∧ 50 ≤ weight ∧
    (ctx.signatureChecker annex
      (some (tapleafHash tapscriptLeafVersion sp.script))).checkSchnorr sig sp.key
        0xFFFFFFFF = .ok () ∧
    (∀ t, sp.lock = some t → ctx.checkLockTime t = true) ∧
    ScriptNum.read false 4 x = some n ∧
    ctx.spentOutputs[ctx.index]? = some coin ∧
    ccvSpk x merkleRoot = some coin.scriptPubKey.code.val ∧
    ctx.tx.body.outputs.val[0]? = some out ∧
    ccvSpk (ScriptNum.encode (n + sp.step)) merkleRoot = some out.scriptPubKey.code.val ∧
    out.value = coin.value ∧ log = ScalarSpec.log ctx

end ScalarSpec

end LeanScript
