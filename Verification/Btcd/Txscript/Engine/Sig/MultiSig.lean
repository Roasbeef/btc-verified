import Txscript.Engine.Sig.LinkOn
import Txscript.Engine.Sig.ParsedSigInfo

/-!
  # `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY`: Go order against the rule

  ## The Go-order model

  `checkMultiSig ops env s` is `opcodeCheckMultiSig` (`txscript/opcode.go`,
  fork revision `9c971df`) statement by statement:

  1. fail in tapscript (`ErrTapscriptCheckMultisig`);
  2. `PopInt` the key count, clamp it with `Int32()`, fail outside
     `[0, 20]`, add it to `numOps` and fail above 201;
  3. pop that many keys (first popped first);
  4. `PopInt` the signature count, clamp, fail outside `[0, keys]`;
  5. pop that many signatures, each as a fresh `parsedSigInfo`;
  6. pop the dummy element and, under NULLDUMMY (`ScriptStrictMultiSig`),
     fail unless it is empty — before any signature is removed or checked;
  7. take `vm.subScript()` and, without an active v0 program, remove every
     signature from it in popping order (`removeSignature`), failing under
     CONST_SCRIPTCODE (policy) on a removal;
  8. the key walk (`multiSigLoop`): `numPubKeys` starts one above the key
     count; each round advances the key, decrements `numPubKeys` and stops
     with false once more signatures than keys remain; an empty current
     signature has the key's encoding checked (policy), failing on an error,
     and skips the key; a signature not yet parsed has its hash type
     (policy) and encoding (DERSIG) checked, failing on an error, and is
     parsed once; a signature that does not parse skips the key; then the
     key's encoding (policy) is checked and a key that does not parse is
     skipped; then the sighash (BIP143 with an active v0 program, whose
     error fails the opcode, legacy otherwise) and verification; a match
     moves to the next signature;
  9. NULLFAIL (policy) on failure, then push the result.

  `checkMultiSigVerify` is `opcodeCheckMultiSigVerify`: the above, then
  `abstractVerify(…, ErrCheckMultiSigVerify)`.

  ## Agreement with the rule

  The Lean rule (`Interpreter.checkMultiSig`, Core's order) reads the counts
  by index, removes the signatures, walks keys and signatures with
  `matchSignatures` (which re-checks a signature's encoding each time it is
  tried and asks `checkEcdsa`), and checks the dummy element last.
  `checkMultiSig_agrees` proves verdict and state agreement for every
  consensus flag word under `PolicyOff`, `ctx.flags = flagsOf env.flags`,
  `env.script = ctx.script`, `env.dstackMinimal = false` (MINIMALDATA off,
  as for every `PopInt` user), `env.ModeAgrees ctx.sigVersion` and
  the checker link on the opcode's queries, `SigLinkOn ops ctx.checker
  ctx.sigVersion (executeQueries ctx (.checkMultiSig verify) s)`
  (`LinkOn.lean`; the walk, `multiSigLoop_agrees`, on the queries of
  `matchSignatures`), each restated from the link on every query as in
  `CheckSig.lean`:

  * the dummy check comes first in Go and last in the rule, but if it fails
    the rule fails too, whether or not the walk fails before it;
  * Go checks a signature's encoding once and caches the parse, the rule
    re-checks it each round; the check is a function of the signature, so the
    first check decides both (`multiSigLoop_agrees`, by induction over the
    keys with the parse cache as invariant);
  * Go stops a round before trying a pair when too few keys remain, the rule
    after trying the previous pair; with at most as many signatures as keys
    at the start these are the same rounds;
  * an empty signature skips the key in Go, after the key's encoding check
    (policy, clear), and fails `checkEcdsa` in the rule
    (`SigLink.ecdsa_nil`).

  Checked claims:
  * `removeSignatures_eq_foldl`: with CONST_SCRIPTCODE clear, removing the
    signatures one by one is the rule's left fold of `findAndDelete`.
  * `cacheGood_fresh`, `getD_append_length`, `set_append_length`,
    `multiSigLoop_false`: the walk's invariant holds of fresh infos; reading
    and writing the current info; the walk stops with false when more
    signatures than keys remain.
  * `multiSigLoop_agrees`: the Go key walk agrees with `matchSignatures`.
  * `checkMultiSig_agrees`: `opcodeCheckMultiSig` (`verify = false`) and
    `opcodeCheckMultiSigVerify` (`verify = true`) agree with the rule's
    `checkMultiSig ctx verify`.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (Context ExecState SigVersion findAndDelete pushEncoding)
open _root_.BtcLean.Script.Interpreter (encodeBool matchSignatures readNumber)

/-- `opcodeCheckMultiSig`'s signature walk (module header, step 8): the keys
from the current one on, the signature infos, `signatureIdx`,
`numSignatures` and `numPubKeys` (before this round's decrement). -/
def multiSigLoop (ops : SigOps) (env : SigEnv) (script : List UInt8) :
    (keys : List (List UInt8)) → (sigs : List ParsedSigInfo) →
      (signatureIdx numSignatures numPubKeys : Nat) → Except SigError Bool
  | keys, sigs, signatureIdx, numSignatures, numPubKeys =>
    if numSignatures = 0 then .ok true
    else
      let numPubKeys := numPubKeys - 1
      if numSignatures > numPubKeys then .ok false
      else
        match keys with
        | [] => .error .panic
        | pubKey :: keys =>
          let info := sigs.getD signatureIdx (ParsedSigInfo.fresh [])
          let rawSig := info.signature
          if rawSig.length = 0 then
            match checkPubKeyEncoding env.flags env.witnessV0Active pubKey with
            | .error e => .error e
            | .ok () =>
              multiSigLoop ops env script keys sigs signatureIdx numSignatures numPubKeys
          else
            let hashType := (rawSig.getLast?.getD 0).toUInt32
            let sig := rawSig.dropLast
            let parsed : Except SigError ParsedSigInfo :=
              if !info.parsed then do
                checkHashTypeEncoding env.flags hashType
                checkSignatureEncoding env.flags sig
                .ok { info with parses := ops.ecdsaSignatureParses sig, parsed := true }
              else .ok info
            match parsed with
            | .error e => .error e
            | .ok info =>
              let sigs := sigs.set signatureIdx info
              if !info.parses then
                multiSigLoop ops env script keys sigs signatureIdx numSignatures numPubKeys
              else
                match checkPubKeyEncoding env.flags env.witnessV0Active pubKey with
                | .error e => .error e
                | .ok () =>
                  if !ops.ecdsaPubKeyParses pubKey then
                    multiSigLoop ops env script keys sigs signatureIdx numSignatures numPubKeys
                  else
                    let hash : Except SigError (List UInt8) :=
                      if env.witnessV0Active then
                        match ops.witnessV0Sighash script hashType with
                        | none => .error .witnessSighash
                        | some h => .ok h
                      else .ok (ops.legacySighash script hashType)
                    match hash with
                    | .error e => .error e
                    | .ok hash =>
                      if ops.ecdsaVerify pubKey sig hash then
                        multiSigLoop ops env script keys sigs (signatureIdx + 1)
                          (numSignatures - 1) numPubKeys
                      else
                        multiSigLoop ops env script keys sigs signatureIdx numSignatures numPubKeys

/-- `opcodeCheckMultiSig`'s signature removal (module header, step 7). -/
def removeSignatures (env : SigEnv) :
    List UInt8 → List (List UInt8) → Except SigError (List UInt8)
  | script, [] => .ok script
  | script, sig :: sigs =>
    let (script, found) := removeSignature script sig
    if env.hasFlag flagConstScriptCode && found then .error .nonConstScriptCode
    else removeSignatures env script sigs

/-- `opcodeCheckMultiSig` (module header). -/
def checkMultiSig (ops : SigOps) (env : SigEnv) (s : ExecState) : Except SigError ExecState := do
  if env.taprootActive then .error .tapscriptCheckMultisig else
  let (numKeys, s) ← popInt env.dstackMinimal s
  let numPubKeys := clampInt32 numKeys
  if numPubKeys < 0 then .error .invalidPubKeyCount else
  if numPubKeys > 20 then .error .invalidPubKeyCount else
  let s := { s with opCount := s.opCount + numPubKeys.toNat }
  if s.opCount > 201 then .error .tooManyOperations else
  let (pubKeys, s) ← popN numPubKeys.toNat s
  let (numSigs, s) ← popInt env.dstackMinimal s
  let numSignatures := clampInt32 numSigs
  if numSignatures < 0 then .error .invalidSignatureCount else
  if numSignatures > numPubKeys then .error .invalidSignatureCount else
  let (signatures, s) ← popN numSignatures.toNat s
  let (dummy, s) ← popByteArray s
  if env.hasFlag flagStrictMultiSig && dummy.length != 0 then .error .sigNullDummy else
  let script := env.subScript s
  let script ← if !env.witnessV0Active then removeSignatures env script signatures else .ok script
  let success ← multiSigLoop ops env script pubKeys (signatures.map ParsedSigInfo.fresh) 0
    numSignatures.toNat (numPubKeys.toNat + 1)
  if !success && env.hasFlag flagNullFail && signatures.any (fun sig => sig.length > 0) then
    .error .nullFail
  else .ok (pushBool success s)

/-- `opcodeCheckMultiSigVerify`: `opcodeCheckMultiSig`, then
`abstractVerify`. -/
def checkMultiSigVerify (ops : SigOps) (env : SigEnv) (s : ExecState) :
    Except SigError ExecState := do
  let s ← checkMultiSig ops env s
  abstractVerify .checkMultiSigVerify s

/-- The parse-cache invariant of the key walk: a parsed signature is
non-empty, passed the encoding check, and caches the parse of the signature
without its hash-type byte. -/
def CacheGood (ops : SigOps) (env : SigEnv) (info : ParsedSigInfo) : Prop :=
  info.parsed = true → info.signature ≠ [] ∧
    checkSignatureEncoding env.flags info.signature.dropLast = .ok () ∧
    info.parses = ops.ecdsaSignatureParses info.signature.dropLast

/-- A fresh signature info satisfies the cache invariant. -/
theorem cacheGood_fresh (ops : SigOps) (env : SigEnv) (sig : List UInt8) :
    CacheGood ops env (ParsedSigInfo.fresh sig) := by
  intro h; cases h

/-- Reading the list `pre ++ x :: tl` at `pre.length` reads `x`. -/
theorem getD_append_length (pre tl : List ParsedSigInfo) (x d : ParsedSigInfo) :
    (pre ++ x :: tl).getD pre.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- Writing the list `pre ++ x :: tl` at `pre.length` replaces `x`. -/
theorem set_append_length (pre tl : List ParsedSigInfo) (x y : ParsedSigInfo) :
    (pre ++ x :: tl).set pre.length y = pre ++ y :: tl := by
  simp

/-- The walk stops with false when signatures remain and more of them than
keys. -/
theorem multiSigLoop_false (ops : SigOps) (env : SigEnv) (code : List UInt8)
    (keys : List (List UInt8)) (sigs : List ParsedSigInfo) (idx : Nat) {n m : Nat}
    (hn : n ≠ 0) (hm : m - 1 < n) : multiSigLoop ops env code keys sigs idx n m = .ok false := by
  rw [multiSigLoop]
  simp [hn, hm]

/-- The Go key walk agrees with the rule's `matchSignatures`: started at the
signature infos `cur` (after the finished ones `pre`), with at most as many
signatures as keys, every info satisfying the cache invariant, both fail or
both return the same verdict, under the checker link on every query. -/
private theorem multiSigLoop_agrees_of_sigLink (ops : SigOps) (env : SigEnv) (ctx : Context)
    (code : List UInt8)
    (hpol : PolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hvt : ctx.sigVersion ≠ .tapscript)
    (hv0 : env.witnessV0Active = decide (ctx.sigVersion = .witnessV0))
    (hlink : SigLink ops ctx.checker ctx.sigVersion) :
    ∀ (keys : List (List UInt8)) (pre cur : List ParsedSigInfo),
      (∀ i ∈ cur, CacheGood ops env i) → cur.length ≤ keys.length →
      Agrees (multiSigLoop ops env code keys (pre ++ cur) pre.length cur.length (keys.length + 1))
        (matchSignatures ctx code (cur.map (·.signature)) keys) := by
  have hder : ∀ x, _root_.BtcLean.Script.Interpreter.checkSignatureEncoding ctx.flags x =
      if hasFlagBit env.flags flagDERSignatures && !x.isEmpty &&
        !_root_.BtcLean.Script.isValidSignatureEncoding x then .error .sigDer else .ok () := by
    intro x; rw [hflags]; rfl
  have hpk := checkPubKeyEncoding_of_policyOff hpol
  have hht := checkHashTypeEncoding_of_policyOff hpol
  intro keys
  induction keys with
  | nil =>
    intro pre cur _ hlen
    have : cur = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this
    simp [multiSigLoop, matchSignatures, Agrees]
  | cons k ks ih =>
    intro pre cur hgood hlen
    cases cur with
    | nil => simp [multiSigLoop, _root_.BtcLean.Script.Interpreter.matchSignatures_nil, Agrees]
    | cons info tl =>
      have hgi := hgood info (by simp)
      have hgt : ∀ i ∈ tl, CacheGood ops env i := fun i hi => hgood i (by simp [hi])
      have htl : tl.length ≤ ks.length := by simp at hlen; omega
      have miss : ∀ info', info'.signature = info.signature → CacheGood ops env info' →
          Agrees (multiSigLoop ops env code ks (pre ++ info' :: tl) pre.length (tl.length + 1)
              (ks.length + 1))
            (if ks.length < tl.length + 1 then .ok false
              else matchSignatures ctx code (info.signature :: tl.map (·.signature)) ks) := by
        intro info' hs' hg'
        by_cases hlt : ks.length < tl.length + 1
        · rw [multiSigLoop_false _ _ _ _ _ _ (by omega) (by omega)]
          simp [hlt, Agrees]
        · simp only [hlt, ite_false]
          have := ih pre (info' :: tl)
            (by
              intro i hi
              simp only [List.mem_cons] at hi
              rcases hi with rfl | hi
              · exact hg'
              · exact hgt i hi)
            (by simp only [List.length_cons]; omega)
          simpa [hs'] using this
      have hit : ∀ info',
          Agrees (multiSigLoop ops env code ks (pre ++ info' :: tl) (pre.length + 1) tl.length
              (ks.length + 1))
            (if ks.length < tl.length then .ok false
              else matchSignatures ctx code (tl.map (·.signature)) ks) := by
        intro info'
        by_cases hlt : ks.length < tl.length
        · rw [multiSigLoop_false _ _ _ _ _ _ (by omega) (by omega)]
          simp [hlt, Agrees]
        · simp only [hlt, ite_false]
          have := ih (pre ++ [info']) tl hgt (by omega)
          simpa using this
      rw [multiSigLoop]
      simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show ¬(tl.length + 1 > ks.length + 1) by omega, getD_append_length, List.map_cons]
      rw [matchSignatures]
      simp only [List.length_map, set_append_length]
      by_cases hs : info.signature = []
      · have h0 : info.signature.length = 0 := by simp [hs]
        have := miss info rfl hgi
        rw [hs] at this
        simp only [↓reduceIte, hder, hs, List.isEmpty_nil, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, bind, Except.bind, hlink.ecdsa_nil, hpk]
        exact this
      · have h0 : info.signature.length ≠ 0 := by simpa using hs
        obtain ⟨init, last, hsig⟩ := List.eq_nil_or_concat info.signature |>.resolve_left hs
        rw [List.concat_eq_append] at hsig
        have hdrop : info.signature.dropLast = init := by rw [hsig, List.dropLast_concat]
        have hne : info.signature.isEmpty = false := by simpa using hs
        have hencG := checkSignatureEncoding_of_policyOff hpol init last
        rw [← hsig, ← hdrop] at hencG
        have hout := hlink.ecdsa info.signature k code ctx.sigVersion hs hvt
        simp only [h0, ↓reduceIte, hder, hne, Bool.not_false, Bool.and_true, hout]
        split
        · rename_i e heq
          cases hp : info.parsed
          · simp only [hp, Bool.not_false, ↓reduceIte, hht, hencG, bind, Except.bind] at heq
            cases hd : (hasFlagBit env.flags flagDERSignatures &&
                !_root_.BtcLean.Script.isValidSignatureEncoding info.signature)
            · rw [hd] at heq
              simp at heq
            · simp [Agrees, bind, Except.bind]
          · simp [hp] at heq
        · rename_i info₁ heq
          have hfacts : info₁.signature = info.signature ∧
              info₁.parses = ops.ecdsaSignatureParses info.signature.dropLast ∧
              CacheGood ops env info₁ ∧
              (hasFlagBit env.flags flagDERSignatures &&
                !_root_.BtcLean.Script.isValidSignatureEncoding info.signature) = false := by
            cases hp : info.parsed
            · simp only [hp, Bool.not_false, ↓reduceIte, hht, hencG, bind, Except.bind] at heq
              cases hd : (hasFlagBit env.flags flagDERSignatures &&
                  !_root_.BtcLean.Script.isValidSignatureEncoding info.signature)
              · rw [hd] at heq
                simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at heq
                subst heq
                refine ⟨rfl, rfl, fun _ => ⟨hs, ?_, rfl⟩, rfl⟩
                rw [hencG, hd]; rfl
              · rw [hd] at heq
                simp at heq
            · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at heq
              subst heq
              obtain ⟨_, henc, hpar⟩ := hgi hp
              refine ⟨rfl, hpar, hgi, ?_⟩
              rw [hencG] at henc
              revert henc
              cases (hasFlagBit env.flags flagDERSignatures &&
                !_root_.BtcLean.Script.isValidSignatureEncoding info.signature) <;> simp
          obtain ⟨hs₁, hp₁, hg₁, hd⟩ := hfacts
          simp only [hd, Bool.false_eq_true, ite_false, bind, Except.bind, hp₁, hpk]
          have hm := miss info₁ hs₁ hg₁
          have hh := hit info₁
          simp only [SigOps.ecdsaOutcome]
          by_cases hP : ops.ecdsaSignatureParses info.signature.dropLast = true
          · by_cases hK : ops.ecdsaPubKeyParses k = true
            · cases hv : ctx.sigVersion with
              | tapscript => exact absurd hv hvt
              | base =>
                rw [hv] at hv0
                by_cases hV : ops.ecdsaVerify k info.signature.dropLast
                    (ops.legacySighash code (info.signature.getLast?.getD 0).toUInt32) = true
                · simpa [hP, hK, hV, hv0] using hh
                · simpa [hP, hK, hV, hv0] using hm
              | witnessV0 =>
                rw [hv] at hv0
                obtain ⟨h, hW⟩ := Option.isSome_iff_exists.mp
                  (hlink.witnessV0Sighash_isSome code (info.signature.getLast?.getD 0).toUInt32)
                by_cases hV : ops.ecdsaVerify k info.signature.dropLast h = true
                · simpa [hP, hK, hV, hW, hv0] using hh
                · simpa [hP, hK, hV, hW, hv0] using hm
            · simpa [hP, hK] using hm
          · simpa [hP] using hm

/-- With CONST_SCRIPTCODE clear, removing the signatures one by one is the
left fold of `findAndDelete` over their pushes. -/
theorem removeSignatures_eq_foldl {env : SigEnv} (hconst : env.hasFlag flagConstScriptCode = false)
    (script : List UInt8) (sigs : List (List UInt8)) :
    removeSignatures env script sigs =
      .ok (sigs.foldl (fun code sig => findAndDelete code (pushEncoding sig)) script) := by
  induction sigs generalizing script with
  | nil => rfl
  | cons sig sigs ih =>
    simp only [removeSignatures, removeSignature, hconst, Bool.false_and, Bool.false_eq_true,
      ite_false, List.foldl_cons]
    exact ih _

/-- `opcodeCheckMultiSig` (`verify = false`) and `opcodeCheckMultiSigVerify`
(`verify = true`) agree with the rule's `checkMultiSig ctx verify`: both
fail, or both succeed with the same state, under `PolicyOff`, MINIMALDATA
off on the data stack, the frame links, the mode correspondence and the
checker link on every query. -/
private theorem checkMultiSig_agrees_of_sigLink (ops : SigOps) (env : SigEnv) (ctx : Context)
    (s : ExecState)
    (verify : Bool) (hpol : PolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmin : env.dstackMinimal = false) (hmode : env.ModeAgrees ctx.sigVersion)
    (hscript : env.script = ctx.script) (hlink : SigLink ops ctx.checker ctx.sigVersion) :
    Agrees (if verify then checkMultiSigVerify ops env s else checkMultiSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkMultiSig ctx verify s) := by
  have hconst : env.hasFlag flagConstScriptCode = false := hpol _ (by decide)
  have hnf' : env.hasFlag 512#32 = false := hpol _ (by decide)
  have hnd : ctx.flags.nullDummy = env.hasFlag flagStrictMultiSig := by rw [hflags]; rfl
  unfold _root_.BtcLean.Script.Interpreter.checkMultiSig
  by_cases htap : ctx.sigVersion = .tapscript
  · rw [htap] at hmode
    have h3 := hmode.2.2
    cases verify <;> simp [htap, checkMultiSigVerify, checkMultiSig, h3, Agrees, bind, Except.bind]
  · have h3 : env.taprootActive = false := by
      cases hv : ctx.sigVersion with
      | base => rw [hv] at hmode; exact hmode.2.2
      | witnessV0 => rw [hv] at hmode; exact hmode.2.2
      | tapscript => exact absurd hv htap
    simp only [htap, ↓reduceIte]
    obtain ⟨stk, a, c, o, p, cs, w⟩ := s
    simp only [checkMultiSigVerify, checkMultiSig, h3, popInt, popByteArray, hmin, bind,
      Except.bind, Bool.false_eq_true, ↓reduceIte]
    cases stk with
    | nil => cases verify <;> simp [Agrees]
    | cons top tail =>
      simp only [readNumber]
      cases hr : _root_.BtcLean.Script.ScriptNum.read false 4 top with
      | none => cases verify <;> simp [Agrees]
      | some n =>
        have hn : |n| < 2 ^ 31 := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hr
        simp only [clampInt32_of_abs_lt hn]
        by_cases hk : n < 0 ∨ 20 < n
        · rcases hk with hk | hk
          · cases verify <;> simp [hk, Agrees]
          · have : ¬ n < 0 := by omega
            cases verify <;> simp [hk, this, Agrees]
        · have hk0 : ¬ n < 0 := by omega
          have hk20 : ¬ n > 20 := by omega
          simp only [hk0, hk20, ↓reduceIte]
          by_cases hops : o + n.toNat > 201
          · have : 201 < o + n.toNat := hops
            cases verify <;> simp [hops, Agrees]
          · have : ¬ 201 < o + n.toNat := hops
            simp only [hops, ↓reduceIte, popN_eq]
            by_cases hk1 : n.toNat ≤ tail.length
            · simp only [hk1, ↓reduceIte]
              cases hd1 : tail.drop n.toNat with
              | nil =>
                have hnone : tail[n.toNat]? = none := by
                  apply List.getElem?_eq_none
                  have := congrArg List.length hd1
                  simp only [List.length_drop, List.length_nil] at this
                  omega
                cases verify <;> simp [hnone, Agrees]
              | cons sc tail2 =>
                have hsc : tail[n.toNat]? = some sc := by
                  rw [← List.head?_drop, hd1]; rfl
                simp only [List.getElem?_cons_succ, hsc]
                cases hr2 : _root_.BtcLean.Script.ScriptNum.read false 4 sc with
                | none => cases verify <;> simp [Agrees]
                | some m =>
                  have hm : |m| < 2 ^ 31 :=
                    _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hr2
                  simp only [clampInt32_of_abs_lt hm]
                  have hT2 : tail.drop (n.toNat + 1) = tail2 := by
                    rw [← List.drop_drop, hd1]; rfl
                  by_cases hs1 : m < 0 ∨ n < m
                  · rcases hs1 with hs1 | hs1
                    · cases verify <;> simp [hs1, Agrees]
                    · have : ¬ m < 0 := by omega
                      have h' : m > n := hs1
                      cases verify <;> simp [hs1, this, Agrees]
                  · have hm0 : ¬ m < 0 := by omega
                    have hmn : ¬ m > n := by omega
                    simp only [hm0, hmn, ↓reduceIte, or_self]
                    by_cases hk2 : m.toNat ≤ tail2.length
                    · simp only [hk2, ↓reduceIte]
                      cases hd2 : tail2.drop m.toNat with
                      | nil =>
                        have hnone : tail[n.toNat + m.toNat + 1]? = none := by
                          rw [show n.toNat + m.toNat + 1 = (n.toNat + 1) + m.toNat by omega,
                            ← List.getElem?_drop, hT2]
                          apply List.getElem?_eq_none
                          have := congrArg List.length hd2
                          simp only [List.length_drop, List.length_nil] at this
                          omega
                        cases verify <;> simp [hnone, Agrees]
                      | cons dummy rest =>
                        have hidx : tail[n.toNat + m.toNat + 1]? = some dummy := by
                          rw [show n.toNat + m.toNat + 1 = (n.toNat + 1) + m.toNat by omega,
                            ← List.getElem?_drop, hT2, ← List.head?_drop, hd2]; rfl
                        have hrest : (top :: tail).drop (n.toNat + m.toNat + 3) = rest := by
                          rw [show n.toNat + m.toNat + 3 = (n.toNat + 1 + 1) + (m.toNat + 1) by
                              omega, ← List.drop_drop, List.drop_succ_cons, hT2, ← List.drop_drop,
                            hd2]; rfl
                        have hsigs : (top :: tail).drop (n.toNat + 2) = tail2 := by
                          rw [List.drop_succ_cons, hT2]
                        have hkeys : (top :: tail).drop 1 = tail := rfl
                        rw [hidx, hrest, hsigs, hkeys]
                        have hsub : env.subScript ⟨rest, a, c, o + n.toNat, p, cs, w⟩ =
                            _root_.BtcLean.Script.Interpreter.scriptCode ctx
                              ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩ := by
                          simp [SigEnv.subScript, SigEnv.lastCodeSep,
                            _root_.BtcLean.Script.Interpreter.scriptCode, hscript]
                        have hkl : (tail.take n.toNat).length = n.toNat := by
                          simp only [List.length_take]; omega
                        have hml : (tail2.take m.toNat).length = m.toNat := by
                          simp only [List.length_take]; omega
                        have hv0 : env.witnessV0Active = decide (ctx.sigVersion = .witnessV0) := by
                          cases hv : ctx.sigVersion with
                          | base => rw [hv] at hmode; simp [hmode.2.1]
                          | witnessV0 => rw [hv] at hmode; simp [hmode.2.1]
                          | tapscript => exact absurd hv htap
                        have hfresh : ((tail2.take m.toNat).map ParsedSigInfo.fresh).map
                            (·.signature) = tail2.take m.toNat := by
                          simp [List.map_map, Function.comp_def, ParsedSigInfo.fresh]
                        cases hv : ctx.sigVersion with
                        | tapscript => exact absurd hv htap
                        | base =>
                          have hv0' : env.witnessV0Active = false := by rw [hv0, hv]; rfl
                          simp only [hv0', Bool.not_false, ↓reduceIte,
                            removeSignatures_eq_foldl hconst, hsub]
                          have hl := multiSigLoop_agrees_of_sigLink ops env ctx
                            (code := List.foldl (fun code sig => findAndDelete code (pushEncoding sig))
                              (_root_.BtcLean.Script.Interpreter.scriptCode ctx
                                ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩) (List.take m.toNat tail2))
                            hpol hflags htap hv0 hlink
                            (tail.take n.toNat) [] ((tail2.take m.toNat).map ParsedSigInfo.fresh)
                            (by
                              intro i hi
                              obtain ⟨sig, _, rfl⟩ := List.mem_map.mp hi
                              exact cacheGood_fresh ops env sig)
                            (by simp only [List.length_map]; omega)
                          simp only [List.nil_append, List.length_nil, List.length_map, hml, hkl,
                            hfresh] at hl
                          rw [hnd]
                          cases hM : matchSignatures ctx
                              (List.foldl (fun code sig => findAndDelete code (pushEncoding sig))
                              (_root_.BtcLean.Script.Interpreter.scriptCode ctx
                                ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩) (List.take m.toNat tail2))
                              (tail2.take m.toNat) (tail.take n.toNat) with
                          | error e =>
                            rw [hM] at hl
                            obtain ⟨e', hL⟩ := Agrees.eq_error hl
                            rw [hL]
                            cases dummy with
                            | nil => cases verify <;> simp [Agrees]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify <;>
                                simp [Agrees]
                          | ok b =>
                            rw [hM] at hl
                            have hL := Agrees.eq_ok hl
                            rw [hL]
                            cases dummy with
                            | nil =>
                              cases verify
                              · cases b <;> simp [hnf', Agrees, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', Agrees, abstractVerify_pushBool]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify
                              · cases b <;> simp [hnf', Agrees, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', Agrees, abstractVerify_pushBool]
                              · simp [Agrees]
                              · simp [Agrees]
                        | witnessV0 =>
                          have hv0' : env.witnessV0Active = true := by rw [hv0, hv]; rfl
                          simp only [hv0', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub,
                            reduceCtorEq]
                          have hl := multiSigLoop_agrees_of_sigLink ops env ctx
                            (code := _root_.BtcLean.Script.Interpreter.scriptCode ctx
                              ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩) hpol hflags htap hv0 hlink
                            (tail.take n.toNat) [] ((tail2.take m.toNat).map ParsedSigInfo.fresh)
                            (by
                              intro i hi
                              obtain ⟨sig, _, rfl⟩ := List.mem_map.mp hi
                              exact cacheGood_fresh ops env sig)
                            (by simp only [List.length_map]; omega)
                          simp only [List.nil_append, List.length_nil, List.length_map, hml, hkl,
                            hfresh] at hl
                          rw [hnd]
                          cases hM : matchSignatures ctx
                              (_root_.BtcLean.Script.Interpreter.scriptCode ctx
                                ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩)
                              (tail2.take m.toNat) (tail.take n.toNat) with
                          | error e =>
                            rw [hM] at hl
                            obtain ⟨e', hL⟩ := Agrees.eq_error hl
                            rw [hL]
                            cases dummy with
                            | nil => cases verify <;> simp [Agrees]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify <;>
                                simp [Agrees]
                          | ok b =>
                            rw [hM] at hl
                            have hL := Agrees.eq_ok hl
                            rw [hL]
                            cases dummy with
                            | nil =>
                              cases verify
                              · cases b <;> simp [hnf', Agrees, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', Agrees, abstractVerify_pushBool]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify
                              · cases b <;> simp [hnf', Agrees, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', Agrees, abstractVerify_pushBool]
                              · simp [Agrees]
                              · simp [Agrees]
                    · have hnone : tail[n.toNat + m.toNat + 1]? = none := by
                        rw [show n.toNat + m.toNat + 1 = (n.toNat + 1) + m.toNat by omega,
                          ← List.getElem?_drop, hT2]
                        exact List.getElem?_eq_none (by omega)
                      cases verify <;> simp [hk2, hnone, Agrees]
            · have hnone : tail[n.toNat]? = none := List.getElem?_eq_none (by omega)
              cases verify <;> simp [hk1, hnone, Agrees]

/-- The Go key walk agrees with the rule's `matchSignatures`: started at the
signature infos `cur` (after the finished ones `pre`), with at most as many
signatures as keys, every info satisfying the cache invariant, and the
checker link on the walk's queries, both fail or both return the same
verdict. -/
theorem multiSigLoop_agrees (ops : SigOps) (env : SigEnv) (ctx : Context) (code : List UInt8)
    (hpol : PolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hvt : ctx.sigVersion ≠ .tapscript)
    (hv0 : env.witnessV0Active = decide (ctx.sigVersion = .witnessV0)) :
    ∀ (keys : List (List UInt8)) (pre cur : List ParsedSigInfo),
      (∀ i ∈ cur, CacheGood ops env i) → cur.length ≤ keys.length →
      SigLinkOn ops ctx.checker ctx.sigVersion
        (_root_.BtcLean.Script.Interpreter.matchSignaturesQueries ctx code
          (cur.map (·.signature)) keys) →
      Agrees (multiSigLoop ops env code keys (pre ++ cur) pre.length cur.length (keys.length + 1))
        (matchSignatures ctx code (cur.map (·.signature)) keys) := by
  intro keys pre cur hgood hlen hlink
  obtain ⟨c, hc, hagree⟩ := hlink.exists_sigLink
  rw [(_root_.BtcLean.Script.Interpreter.matchSignatures_congr hagree).1]
  exact multiSigLoop_agrees_of_sigLink ops env { ctx with checker := c } code hpol hflags hvt hv0
    hc keys pre cur hgood hlen

/-- `opcodeCheckMultiSig` (`verify = false`) and `opcodeCheckMultiSigVerify`
(`verify = true`) agree with the rule's `checkMultiSig ctx verify`: both
fail, or both succeed with the same state, under `PolicyOff`, MINIMALDATA
off on the data stack, the frame links, the mode correspondence and the
checker link on the opcode's queries. -/
theorem checkMultiSig_agrees (ops : SigOps) (env : SigEnv) (ctx : Context) (s : ExecState)
    (verify : Bool) (hpol : PolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmin : env.dstackMinimal = false) (hmode : env.ModeAgrees ctx.sigVersion)
    (hscript : env.script = ctx.script)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx (.checkMultiSig verify) s)) :
    Agrees (if verify then checkMultiSigVerify ops env s else checkMultiSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkMultiSig ctx verify s) := by
  obtain ⟨c, hc, hagree⟩ := hlink.exists_sigLink
  rw [checkMultiSig_congr hagree]
  exact checkMultiSig_agrees_of_sigLink ops env { ctx with checker := c } s verify hpol hflags
    hmin hmode hscript hc

end Sig
end TxscriptEngine
end Perennial
