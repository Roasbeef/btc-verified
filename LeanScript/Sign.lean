import LeanScript.Policy

/-!
  # Signing a leaf spend

  Signing is kept apart from satisfying but composes with it. Given a spend
  (`SpendContext`: the transaction, the input index and the spent outputs),
  a compiled leaf script and a signing oracle (key → 32-byte message →
  signature), `signedMaterial` computes, for every key the condition may
  ask for, the BIP341/BIP342 signature hash the leaf's `OP_CHECKSIG` /
  `OP_CHECKSIGADD` commits to (`SIGHASH_DEFAULT`, the leaf's tapleaf hash,
  key version 0, no executed `OP_CODESEPARATOR`, no annex) and asks the
  oracle to sign it. The satisfier then turns that material into the stack
  items, and `Leaf.witness` appends the script and control block: the
  complete witness for the input.

  The signature hash depends on the transaction only through its body, so
  signing the unsigned transaction and then inserting the witness is
  sound; the tree and state-machine layers, which emit pre-signed
  transactions, build on `leafSighash` and `accepted_of_signed`.

  Checked claims:
  * `sigOk_of_signer`: a 64-byte signature that verifies under the key on
    the leaf's signature hash is accepted by the spend's tapscript checker.
  * `signed_of_signer`: if the oracle's signature for a key verifies, the
    material's offer counts the key as signed.
  * `holds_of_verifyTaproot`: an accepted leaf spend makes the policy hold
    for the offer of its stack items.
  * `accepted_of_signed`: when the condition holds for the offer of the
    signed material, the satisfier returns stack items whose complete
    witness is accepted by `verifyTaproot`.
-/

namespace LeanScript

open BtcLean BtcLean.Script

/-- A signing oracle: a signature on a 32-byte message under an x-only
key, if the oracle holds that key. -/
abbrev Signer := (key msg : List UInt8) → Option (List UInt8)

/-- The BIP342 script-path extension of a tapscript leaf with no executed
`OP_CODESEPARATOR`. -/
def leafExtension (script : List UInt8) : Sighash.ScriptPathExtension :=
  { tapleafHash := tapleafHash tapscriptLeafVersion script }

/-- The `SIGHASH_DEFAULT` signature hash every signature check of a leaf
script commits to, without annex. -/
def leafSighash (ctx : SpendContext) (script : List UInt8) : Option Hash256 :=
  Sighash.taproot ctx.spentOutputs ctx.tx ctx.index 0 none (some (leafExtension script))

/-- The leaf-spending checker of a spend: its tapscript answers for the leaf,
with no annex. -/
def leafEnv (ctx : SpendContext) (script : List UInt8) : Env :=
  Env.tapscript (ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script)))

/-- Material for spending a leaf: each key's signature is the oracle's
signature on the leaf's signature hash; the secrets are given. -/
def signedMaterial (ctx : SpendContext) (script : List UInt8) (signer : Signer)
    (preimages : List (List UInt8)) : Material where
  signature key := (leafSighash ctx script).bind fun h => signer key h.bytes
  preimages := preimages

/-- A 64-byte signature that `Schnorr.verify` accepts under a key on the
leaf's signature hash is accepted by the spend's tapscript checker. -/
theorem sigOk_of_signer {ctx : SpendContext} {script key sig : List UInt8} {h : Hash256}
    (hh : leafSighash ctx script = some h) (hlen : sig.length = 64)
    (hver : Secp256k1.Schnorr.verify key h.bytes sig = true) :
    (leafEnv ctx script).sigOk sig key = true := by
  have hok : ctx.checkSchnorrSignature none (some (leafExtension script)) sig key = .ok () := by
    rw [SpendContext.checkSchnorrSignature_eq_ok_iff]
    exact ⟨0, sig, h, by simp [SpendContext.schnorrHashType, hlen], hh, hver⟩
  rw [leafEnv, Env.tapscript_sigOk_eq_true, SpendContext.signatureChecker_checkSchnorr]
  exact congrArg (Except.mapError SpendContext.schnorrScriptError) hok

/-- If the oracle's signature for a key on the leaf's signature hash is 64
bytes and verifies, the signed material's offer counts the key as
signed. -/
theorem signed_of_signer {ctx : SpendContext} {script : List UInt8} {signer : Signer}
    {preimages : List (List UInt8)} {key sig : List UInt8} {h : Hash256}
    (hh : leafSighash ctx script = some h) (hsig : signer key h.bytes = some sig)
    (hlen : sig.length = 64) (hver : Secp256k1.Schnorr.verify key h.bytes sig = true) :
    (Offer.ofMaterial (leafEnv ctx script) (signedMaterial ctx script signer preimages)).signed
      key :=
  ⟨sig, by simp [signedMaterial, hh, hsig], by rintro rfl; simp at hlen,
    sigOk_of_signer hh hlen hver⟩

/-- **Signed spends are accepted.** For a well-formed `.bool` policy whose
compiled leaf is proved against the program by a control block of leaf
version `0xc0`, with TAPROOT, CLTV and CSV active: if the policy holds for
the offer of the oracle-signed material, the satisfier returns stack items,
and given room for the policy's peak, `verifyTaproot` accepts the complete
witness (items, script, control block). -/
theorem accepted_of_signed (c : Policy .bool) (hwf : c.wellFormed = true) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control c.compile = true) (signer : Signer)
    (preimages : List (List UInt8))
    (hholds : c.Holds (Offer.ofMaterial (leafEnv ctx c.compile)
      (signedMaterial ctx c.compile signer preimages))) :
    ∃ stack, c.satisfy (leafEnv ctx c.compile) (signedMaterial ctx c.compile signer preimages) =
        some stack ∧
      (stack.length + c.peak ≤ 1000 →
        verifyTaproot flags ctx (Leaf.witness stack c.compile control) program = .ok ()) := by
  obtain ⟨stack, hs⟩ := Option.isSome_iff_exists.mp (Cond.satisfy_complete Prim.spec _ _ c hholds)
  refine ⟨stack, hs, fun hroom => ?_⟩
  exact (Leaf.verifyTaproot_iff Prim.spec c hwf hcltv hcsv ctx hcb hversion hpath hroom).mpr
    (Cond.satisfy_sound Prim.spec _ _ c hs)

/-- An accepted script-path spend of a well-formed `.bool` policy's
compiled leaf (control block of leaf version `0xc0` proving it against the
program, TAPROOT, CLTV and CSV active) makes the policy hold for the offer
of its stack items under the leaf's checker. -/
theorem holds_of_verifyTaproot (c : Policy .bool) (hwf : c.wellFormed = true) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {program control : List UInt8} {cb : Taproot.ControlBlock}
    (hcb : Taproot.ControlBlock.parse control = some cb)
    (hversion : cb.leafVersion = tapscriptLeafVersion)
    (hpath : Taproot.verifyScriptPath program control c.compile = true)
    {stack : List (List UInt8)}
    (h : verifyTaproot flags ctx (Leaf.witness stack c.compile control) program = .ok ()) :
    c.Holds (Offer.ofWitness (leafEnv ctx c.compile) stack) :=
  Cond.eval_holds Prim.spec _ c
    (Leaf.eval_of_verifyTaproot Prim.spec c hwf hcltv hcsv ctx hcb hversion hpath h)

end LeanScript
