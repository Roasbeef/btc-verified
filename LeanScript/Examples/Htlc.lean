import LeanScript.Sign
import LeanScript.Surface.Policy

/-!
  # Example: a hash-time-locked contract

  The recipient spends with the preimage of `payment`; after the absolute
  lock time `timeout`, the sender takes the coins back:

  `OP_IF OP_SIZE <32> OP_EQUALVERIFY OP_SHA256 <payment> OP_EQUAL OP_VERIFY
  <recipient> OP_CHECKSIG OP_ELSE <timeout> OP_CHECKLOCKTIMEVERIFY OP_DROP
  <sender> OP_CHECKSIG OP_ENDIF`

  It is written with named branches (`policy`), which generates the branch
  type `htlc.Branch`, the satisfier `htlc.satisfy` selecting a branch and
  the theorem `htlc.spend` (an accepted spend makes `claim` or `refund`
  hold). `htlc_eq_core` keeps the hand-written core term it stands for.

  Checked claims:
  * `htlc_eq_core`: `htlc` is the hand-written `orIf` term.
  * `htlc_wellFormed`: well formed for 32-byte keys, a 32-byte digest and a
    lock time below `2 ^ 31`.
  * `htlc_spend`: every spend the Taproot rule accepts through the leaf
    reveals a 32-byte SHA-256 preimage of `payment` and is signed by the
    recipient, or satisfies the lock time `timeout` and is signed by the
    sender.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script

/-- The hash-time-locked contract. -/
policy htlc (payment recipient sender : List UInt8) (timeout : Nat) where
  | claim  => sha256 payment, sig recipient
  | refund => after timeout, sig sender

/-- The HTLC is the hand-written core term: an `orIf` of the claim path (the
preimage, made `.verify`, then the recipient's signature) and the refund
path (the lock time, then the sender's signature). -/
theorem htlc_eq_core (payment recipient sender : List UInt8) (timeout : Nat) :
    htlc payment recipient sender timeout =
      .orIf (.andThen (.verify (Policy.sha256 payment)) (Policy.pk recipient))
        (.andThen (Policy.after timeout) (Policy.pk sender)) := rfl

/-- The HTLC is well formed for 32-byte keys, a 32-byte digest and a lock
time below `2 ^ 31`. -/
theorem htlc_wellFormed {payment recipient sender : List UInt8} {timeout : Nat}
    (hp : payment.length = 32) (hr : recipient.length = 32) (hs : sender.length = 32)
    (ht : timeout < 2 ^ 31) : (htlc payment recipient sender timeout).wellFormed = true := by
  simp [htlc, Policy.pk, Policy.sha256, Policy.after, Policy.wellFormed, Cond.wellFormed,
    Prim.spec, Prim.wellFormed, keyLength, HashFn.digestLength, hp, hr, hs,
    show timeout < 2147483648 by omega]

/-- **The HTLC theorem.** Every spend the Taproot rule (with TAPROOT, CLTV
and CSV) accepts through the HTLC leaf reveals, among its witness items, a
32-byte preimage of `payment` under SHA-256 and carries a signature
verifying for the recipient; or the spend satisfies the absolute lock time
`timeout` and carries a signature verifying for the sender. -/
theorem htlc_spend {payment recipient sender : List UInt8} {timeout : Nat}
    (hp : payment.length = 32) (hr : recipient.length = 32) (hs : sender.length = 32)
    (ht : timeout < 2 ^ 31) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (ctx : SpendContext)
    {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control
      (htlc payment recipient sender timeout).compile = true)
    {stack : List (List UInt8)}
    (h : verifyTaproot flags ctx
      (Leaf.witness stack (htlc payment recipient sender timeout).compile control) program =
        .ok ()) :
    let env := leafEnv ctx (htlc payment recipient sender timeout).compile
    ((∃ x ∈ stack, x.length = 32 ∧ Sha256.sha256 x = payment) ∧
        ∃ sig ∈ stack, sig ≠ [] ∧ env.sigOk sig recipient = true) ∨
      (ctx.checkLockTime timeout = true ∧ ∃ sig ∈ stack, sig ≠ [] ∧ env.sigOk sig sender = true) :=
  holds_of_verifyTaproot (htlc payment recipient sender timeout)
    (htlc_wellFormed hp hr hs ht) hcltv hcsv ctx hcb hversion hpath h

end LeanScript.Examples
