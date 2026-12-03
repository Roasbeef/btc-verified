import Txscript.Engine.Sig.Verifier

/-!
  # The calls of the signature opcodes against the Lean signature checker

  The Lean rule asks its `SignatureChecker` two questions:
  `checkEcdsa sig pubkey scriptCode sigVersion` and `checkSchnorr sig pubkey
  codeSeparatorPosition`. The Schnorr answer also names Core's error code for
  a failure; the link compares only whether it succeeded (`isOk`), because
  the fork names its Schnorr failures differently (finding 36). The fork
  answers the same questions by a sequence of calls, with early exits.
  `SigOps.ecdsaOutcome` and `SigOps.schnorrOutcome` are those sequences as
  Booleans:

  * ECDSA (`opcodeCheckSig` legacy and v0, and the `opcodeCheckMultiSig`
    loop): the last byte is the hash type; the key parses
    (`ECDSAPubKeyParses`), the signature without the hash-type byte parses
    (`ECDSASignatureParses`), the sighash for that hash type is defined, and
    `ECDSAVerify` accepts. (`opcodeCheckMultiSig` parses the signature before
    the key, the single-signature path the key first; the conjunction is the
    same.)
  * Schnorr (`opcodeCheckSig` and `opcodeCheckSigAdd` in tapscript, 32-byte
    key, non-empty signature): `parseTaprootSigAndPubKey` succeeds, the
    tapscript sighash is defined, and `SchnorrVerify` accepts.

  `SigLink ops checker v` says the checker the Lean context carries, for a
  script run under signature version `v`, is answered by these sequences: an
  empty ECDSA signature never verifies; a non-empty one verifies exactly when
  `ecdsaOutcome` holds; and, when `v` is tapscript, a non-empty Schnorr
  signature under a 32-byte key verifies exactly when `schnorrOutcome` holds.
  The Schnorr clause is asked only of tapscript, the one signature version
  whose signature opcodes call `checkSchnorr`: the Lean rule runs base and
  witness v0 scripts with `signatureChecker none none`, whose `checkSchnorr`
  constantly fails. It also records the precondition that the BIP143
  sighash call never fails (`calcWitnessSignatureHashRaw` errors only on an
  input index past the last input, which the engine never passes; finding
  18), because `opcodeCheckMultiSig` propagates that error where the rule
  has none.

  The opcode theorems take `SigLinkOn` (`LinkOn.lean`), the same clauses
  asked only of the queries the opcode makes; `SigLink.on` derives it from
  `SigLink`.

  `sigLink_ofSpend` proves `SigLink` for the instantiation the contracts
  target (`SigOps.ofSpend`) and the Lean transaction checker
  `SpendContext.signatureChecker` (`Spend/Checker.lean`), Core's
  `GenericTransactionSignatureChecker`, under every signature version;
  `sigLink_ofSpend_of_ne_tapscript` proves it, outside tapscript, for the
  checker of any annex and tapleaf hash, in particular the rule's
  `signatureChecker none none`. This is where the fork's order of
  parse checks is shown to give Core's verdict:

  * Core does not check the key or the lax parse separately: `CPubKey::Verify`
    fails on either. `Ecdsa.verifyEncoded` likewise fails on a key that does
    not parse, a signature the lax parser rejects, and (through `verify`) a
    lax parse with `r = 0` or `s = 0`, which is the fork's
    `ECDSASignatureParses` failing on a structurally valid signature
    (`verifyEncoded_eq_and_parses`).
  * BIP341 fixes the hash type and body by length exactly as
    `parseTaprootSigAndPubKey` does, and `Schnorr.verify` fails on a key that
    does not lift or a body `SchnorrSignatureParse` rejects, so the two
    parse errors the fork returns early are failures in the rule as well.

  Checked claims:
  * `verifyEncoded_eq_and_parses`: Core's ECDSA verdict is false unless the
    key parses and the lax parse has both values nonzero.
  * `sigLink_ofSpend`: the fork's call sequences on the Lean instantiation
    answer the Lean transaction checker's questions, for every spend, annex,
    tapleaf hash and signature version.
  * `sigLink_ofSpend_of_ne_tapscript`: outside tapscript they answer the
    questions of the spend's checker with any annex and tapleaf hash.
  * `parseTaprootSigAndPubKey_zero_hashType`: under a key that parses, the
    fork rejects a 65-byte signature with hash type `0x00` as a length
    error, where Core reports a hash-type error (finding 36).
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean (Hash256)
open _root_.BtcLean.Script (SignatureChecker SigVersion SpendContext)
open _root_.BtcLean.Secp256k1

/-- The ECDSA call sequence of the fork on a non-empty signature (hash-type
byte last), a key and a script code, under a signature version (module
header). Tapscript has no ECDSA. -/
def SigOps.ecdsaOutcome (ops : SigOps) (v : SigVersion) (fullSig pubKey code : List UInt8) :
    Bool :=
  let hashType := (fullSig.getLast?.getD 0).toUInt32
  let sig := fullSig.dropLast
  let sigHash : Option (List UInt8) :=
    match v with
    | .base => some (ops.legacySighash code hashType)
    | .witnessV0 => ops.witnessV0Sighash code hashType
    | .tapscript => none
  ops.ecdsaPubKeyParses pubKey && ops.ecdsaSignatureParses sig &&
    match sigHash with
    | some h => ops.ecdsaVerify pubKey sig h
    | none => false

/-- The Schnorr call sequence of the fork on a non-empty signature and a
32-byte key, given the code-separator position (module header). -/
def SigOps.schnorrOutcome (ops : SigOps) (sig pubKey : List UInt8) (codeSepPos : UInt32) : Bool :=
  match parseTaprootSigAndPubKey ops pubKey sig with
  | .error _ => false
  | .ok (body, hashType) =>
    match ops.tapscriptSighash hashType codeSepPos with
    | some h => ops.schnorrVerify pubKey body h
    | none => false

/-- Under a key that parses, the fork rejects a 65-byte signature whose last
byte is `0x00` with `ErrInvalidTaprootSigLen` (`invalidTaprootSigLen`),
where Core's check reports `SCRIPT_ERR_SCHNORR_SIG_HASHTYPE` (finding 36). -/
theorem parseTaprootSigAndPubKey_zero_hashType (ops : SigOps) {pubKey sig : List UInt8}
    (hk : ops.schnorrPubKeyParses pubKey = true) (h65 : sig.length = 65)
    (hz : sig.getD 64 0 = 0) :
    parseTaprootSigAndPubKey ops pubKey sig = .error .invalidTaprootSigLen := by
  have h64 : 64 < sig.length := by omega
  have hz' : sig[64] = 0 := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h64] using hz
  simp [parseTaprootSigAndPubKey, hk, h65, hz']

/-- The checker of the Lean context, for a script run under signature version
`v`, is answered by the fork's call sequences (module header). -/
structure SigLink (ops : SigOps) (checker : SignatureChecker) (v : SigVersion) : Prop where
  /-- An empty ECDSA signature never verifies. -/
  ecdsa_nil : ∀ pubKey code v', checker.checkEcdsa [] pubKey code v' = false
  /-- A non-empty ECDSA signature verifies exactly when the fork's sequence
  accepts it. -/
  ecdsa : ∀ sig pubKey code v', sig ≠ [] → v' ≠ .tapscript →
    checker.checkEcdsa sig pubKey code v' = ops.ecdsaOutcome v' sig pubKey code
  /-- The BIP143 sighash call never fails. -/
  witnessV0Sighash_isSome : ∀ code hashType, (ops.witnessV0Sighash code hashType).isSome
  /-- In tapscript, a non-empty Schnorr signature under a 32-byte key
  verifies exactly when the fork's sequence accepts it. -/
  schnorr : v = .tapscript → ∀ sig pubKey pos, sig ≠ [] → pubKey.length = 32 →
    (checker.checkSchnorr sig pubKey pos).isOk = ops.schnorrOutcome sig pubKey pos

/-- Core's ECDSA verdict (`Ecdsa.verifyEncoded false`) is false unless the key
parses as SEC1 and the lax DER parse has both values nonzero. -/
theorem verifyEncoded_eq_and_parses (pubKey sig msgHash : List UInt8) :
    Ecdsa.verifyEncoded false pubKey sig msgHash =
      ((parseSec1 pubKey).isSome && laxSignatureParses sig &&
        Ecdsa.verifyEncoded false pubKey sig msgHash) := by
  unfold Ecdsa.verifyEncoded laxSignatureParses
  split
  · cases hP : parseSec1 pubKey with
    | none => simp
    | some P =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false,
        Option.isSome_some, Bool.true_and]
      cases hl : Der.parseLax sig with
      | none => simp
      | some rs =>
        obtain ⟨r, s⟩ := rs
        simp only
        by_cases hr : r = 0
        · subst hr
          simp [Ecdsa.verifyLowS, Ecdsa.verify_eq_false_of_r_eq_zero]
        · by_cases hs : s = 0
          · subst hs
            simp [Ecdsa.verifyLowS, Ecdsa.normalizeS, Ecdsa.verify_eq_false_of_s_eq_zero]
          · simp [hr, hs]
  · simp

/-- The fork's call sequences on the Lean instantiation `SigOps.ofSpend`
answer the questions of the Lean transaction checker of the same spend,
annex and tapleaf hash, under every signature version. -/
theorem sigLink_ofSpend (sc : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256)
    (v : SigVersion) :
    SigLink (SigOps.ofSpend sc annex leaf) (sc.signatureChecker annex (some leaf)) v where
  ecdsa_nil _ _ _ := rfl
  ecdsa sig pubKey code v hne hv := by
    obtain ⟨init, last, rfl⟩ := List.eq_nil_or_concat sig |>.resolve_left hne
    cases v with
    | base =>
      simp only [SpendContext.signatureChecker, SpendContext.checkEcdsa, SigOps.ecdsaOutcome,
        SpendContext.ecdsaSighash, SigOps.ofSpend, List.concat_eq_append, List.getLast?_concat,
        Option.getD_some, List.dropLast_concat]
      exact verifyEncoded_eq_and_parses _ _ _
    | witnessV0 =>
      simp only [SpendContext.signatureChecker, SpendContext.checkEcdsa, SigOps.ecdsaOutcome,
        SpendContext.ecdsaSighash, SigOps.ofSpend, List.concat_eq_append, List.getLast?_concat,
        Option.getD_some, List.dropLast_concat]
      exact verifyEncoded_eq_and_parses _ _ _
    | tapscript => exact absurd rfl hv
  witnessV0Sighash_isSome _ _ := rfl
  schnorr _ sig pubKey pos hne hlen := by
    -- Only the verdict is compared: renaming the error keeps `isOk`.
    have hisOk : ∀ x : Except _root_.BtcLean.Script.SpendError Unit,
        (x.mapError SpendContext.schnorrScriptError).isOk =
          (match x with
            | Except.ok PUnit.unit => true
            | Except.error _ => false) := by
      intro x; rcases x with _ | ⟨⟩ <;> rfl
    rw [SpendContext.signatureChecker_checkSchnorr, hisOk]
    simp only [SigOps.schnorrOutcome, parseTaprootSigAndPubKey,
      SigOps.ofSpend, SpendContext.checkSchnorrSignature, SpendContext.verifySchnorrWith]
    have hv : ∀ m b, Schnorr.verify pubKey m b = true →
        (parseXOnly pubKey).isSome = true ∧
          _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses b = true := fun m b h =>
      ⟨_root_.BtcLean.Btcd.ScriptCrypto.parseXOnly_isSome_of_verify h,
        _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses_of_verify h⟩
    have hnx : (parseXOnly pubKey).isSome = false → ∀ m b, Schnorr.verify pubKey m b = false :=
      fun hx m b => Bool.eq_false_iff.mpr fun h => by simp [(hv m b h).1] at hx
    have hnp : ∀ b, _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses b = false →
        ∀ m, Schnorr.verify pubKey m b = false :=
      fun b hp m => Bool.eq_false_iff.mpr fun h => by simp [(hv m b h).2] at hp
    -- The rule side, for a hash type and a body, when the body cannot verify.
    have hrule : ∀ (ht : UInt8) (b : List UInt8), (∀ m, Schnorr.verify pubKey m b = false) →
        (match (match _root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht
            annex (some { tapleafHash := leaf, codeSeparatorPosition := pos }) with
          | none => (Except.error _root_.BtcLean.Script.SpendError.schnorrSigHashType :
              Except _root_.BtcLean.Script.SpendError Unit)
          | some sighash => if Schnorr.verify pubKey sighash.bytes b = true then Except.ok ()
              else Except.error _root_.BtcLean.Script.SpendError.schnorrSig) with
          | Except.ok PUnit.unit => true
          | Except.error _ => false) = false := by
      intro ht b hb
      cases _root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht annex
        (some { tapleafHash := leaf, codeSeparatorPosition := pos }) <;> simp [hb]
    -- The two sides agree once both parse checks pass.
    have hboth : ∀ (ht : UInt8) (b : List UInt8),
        (match (match _root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht
            annex (some { tapleafHash := leaf, codeSeparatorPosition := pos }) with
          | none => (Except.error _root_.BtcLean.Script.SpendError.schnorrSigHashType :
              Except _root_.BtcLean.Script.SpendError Unit)
          | some sighash => if Schnorr.verify pubKey sighash.bytes b = true then Except.ok ()
              else Except.error _root_.BtcLean.Script.SpendError.schnorrSig) with
          | Except.ok PUnit.unit => true
          | Except.error _ => false) =
        (match Option.map (fun x => x.bytes)
            (_root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht annex
              (some { tapleafHash := leaf, codeSeparatorPosition := pos })) with
          | some h => Schnorr.verify pubKey h b
          | none => false) := by
      intro ht b
      cases _root_.BtcLean.Script.Sighash.taproot sc.spentOutputs sc.tx sc.index ht annex
        (some { tapleafHash := leaf, codeSeparatorPosition := pos }) with
      | none => rfl
      | some sh =>
        simp only [Option.map_some]
        cases Schnorr.verify pubKey sh.bytes b <;> rfl
    by_cases h64 : sig.length = 64
    · simp only [h64, ↓reduceIte]
      by_cases hx : (parseXOnly pubKey).isSome = true
      · by_cases hp : _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses sig = true
        · simp only [hx, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hboth 0 sig
        · rw [Bool.not_eq_true] at hp
          simp only [hx, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact hrule 0 sig (hnp sig hp)
      · rw [Bool.not_eq_true] at hx
        simp only [hx, Bool.not_false, ↓reduceIte]
        exact hrule 0 sig (fun m => hnx hx m sig)
    · simp only [h64, ↓reduceIte]
      by_cases h65 : sig.length = 65
      · have hlast : sig.getLast? = some (sig.getD 64 0) := by
          rw [List.getLast?_eq_getElem?, h65, List.getD_eq_getElem?_getD]
          have : 64 < sig.length := by omega
          simp [List.getElem?_eq_getElem this]
        have hdrop : sig.dropLast = sig.take 64 := by
          rw [List.dropLast_eq_take, h65]
        simp only [h65, ↓reduceIte, true_and, hlast, hdrop, Option.some.injEq, Option.getD_some]
        by_cases hg : sig.getD 64 0 = 0
        · simp only [hg, ↓reduceIte, ne_eq, not_true_eq_false]
          cases (parseXOnly pubKey).isSome <;> rfl
        · simp only [hg, ↓reduceIte, ne_eq, not_false_eq_true]
          by_cases hx : (parseXOnly pubKey).isSome = true
          · by_cases hp : _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses (sig.take 64) = true
            · simp only [hx, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact hboth _ _
            · rw [Bool.not_eq_true] at hp
              simp only [hx, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              exact hrule _ _ (hnp _ hp)
          · rw [Bool.not_eq_true] at hx
            simp only [hx, Bool.not_false, ↓reduceIte]
            exact hrule _ _ (fun m => hnx hx m _)
      · simp only [h65, ↓reduceIte, false_and]
        cases (parseXOnly pubKey).isSome <;> rfl

/-- Outside tapscript, the fork's call sequences on the Lean instantiation
`SigOps.ofSpend sc annex leaf` answer the questions of the spend's checker
with any annex and tapleaf hash, in particular the checker
`sc.signatureChecker none none` the Lean rule runs base and witness v0
scripts with. -/
theorem sigLink_ofSpend_of_ne_tapscript (sc : SpendContext) (annex annex' : Option (List UInt8))
    (leaf : Hash256) (leaf' : Option Hash256) (v : SigVersion) (hv : v ≠ .tapscript) :
    SigLink (SigOps.ofSpend sc annex leaf) (sc.signatureChecker annex' leaf') v where
  ecdsa_nil := (sigLink_ofSpend sc annex leaf v).ecdsa_nil
  ecdsa := (sigLink_ofSpend sc annex leaf v).ecdsa
  witnessV0Sighash_isSome := (sigLink_ofSpend sc annex leaf v).witnessV0Sighash_isSome
  schnorr h := absurd h hv

end Sig
end TxscriptEngine
end Perennial
