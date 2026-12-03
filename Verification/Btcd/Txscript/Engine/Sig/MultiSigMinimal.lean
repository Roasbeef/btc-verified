import Txscript.Engine.Sig.MultiSig
import Txscript.Engine.Sig.StackMinimal
import Txscript.Engine.Sig.EncodingMinimal
import Txscript.Engine.LiftMinimal

/-!
  # `OP_CHECKMULTISIG(VERIFY)` with MINIMALDATA on: the model against the rule

  `MultiSig.lean` proves the Go-order model `checkMultiSig` equal in verdict
  and state to the rule under `PolicyOff` and `env.dstackMinimal = false`.
  Here MINIMALDATA is free: the flag word may have its MINIMALDATA bit set
  (`SigPolicyOff`, the signature policy bits clear), and the data stack's
  minimal flag may be either value.

  The key walk reads no MINIMALDATA bit, so `multiSigLoop_agrees` holds
  under `SigPolicyOff` with the same proof
  (`multiSigLoop_agrees_policyMinimal`). The two counts are read with
  `popInt env.dstackMinimal`, which is `ScriptNum.read env.dstackMinimal 4`;
  the rule reads them with `ScriptNum.read false 4`. A successful read under
  either flag is a successful plain read of the same value
  (`read_false_of_read`), after which both sides run the same steps; a failed
  read under the model's flag makes the model fail. So the model agrees with
  the rule accept-only (`AgreesStrict`, `StackMinimal.lean`):
  `checkMultiSig_agrees_minimal`. The proof is that of
  `checkMultiSig_agrees` with the reads under the model's flag.

  Checked claims:
  * `multiSigLoop_agrees_policyMinimal`: the Go key walk agrees with
    `matchSignatures` under `SigPolicyOff`.
  * `checkMultiSig_agrees_minimal`: `opcodeCheckMultiSig(Verify)`'s model
    agrees accept-only with the rule's `checkMultiSig ctx verify` under
    `SigPolicyOff`, for either value of the data stack's minimal flag.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (Context ExecState SigVersion findAndDelete pushEncoding)
open _root_.BtcLean.Script.Interpreter (encodeBool matchSignatures readNumber)

/-- With every policy bit but MINIMALDATA clear, the Go key walk agrees with
the rule's `matchSignatures`: started at the
signature infos `cur` (after the finished ones `pre`), with at most as many
signatures as keys, every info satisfying the cache invariant, both fail or
both return the same verdict, under the checker link on every query. -/
private theorem multiSigLoop_agrees_policyMinimal_of_sigLink (ops : SigOps) (env : SigEnv)
    (ctx : Context)
    (code : List UInt8)
    (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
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
  have hpk := checkPubKeyEncoding_of_sigPolicyOff hpol
  have hht := checkHashTypeEncoding_of_sigPolicyOff hpol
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
        have hencG := checkSignatureEncoding_of_sigPolicyOff hpol init last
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

/-- With every policy bit but MINIMALDATA clear and either value of the data
stack's minimal flag, `opcodeCheckMultiSig` (`verify = false`) and
`opcodeCheckMultiSigVerify` (`verify = true`) agree accept-only with the
rule's `checkMultiSig ctx verify`: a success of the model is the rule's
success with the same state, and a failure of the rule is a failure of the
model, under the frame links, the mode correspondence and the checker
link on every query. -/
private theorem checkMultiSig_agrees_minimal_of_sigLink (ops : SigOps) (env : SigEnv)
    (ctx : Context) (s : ExecState)
    (verify : Bool) (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion)
    (hscript : env.script = ctx.script) (hlink : SigLink ops ctx.checker ctx.sigVersion) :
    AgreesStrict (if verify then checkMultiSigVerify ops env s else checkMultiSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkMultiSig ctx verify s) := by
  have hconst : env.hasFlag flagConstScriptCode = false := hpol _ (by decide)
  have hnf' : env.hasFlag 512#32 = false := hpol _ (by decide)
  have hnd : ctx.flags.nullDummy = env.hasFlag flagStrictMultiSig := by rw [hflags]; rfl
  unfold _root_.BtcLean.Script.Interpreter.checkMultiSig
  by_cases htap : ctx.sigVersion = .tapscript
  · rw [htap] at hmode
    have h3 := hmode.2.2
    cases verify <;> simp
        [htap, checkMultiSigVerify, checkMultiSig, h3, AgreesStrict, bind, Except.bind]
  · have h3 : env.taprootActive = false := by
      cases hv : ctx.sigVersion with
      | base => rw [hv] at hmode; exact hmode.2.2
      | witnessV0 => rw [hv] at hmode; exact hmode.2.2
      | tapscript => exact absurd hv htap
    simp only [htap, ↓reduceIte]
    obtain ⟨stk, a, c, o, p, cs, w⟩ := s
    simp only [checkMultiSigVerify, checkMultiSig, h3, popInt, popByteArray, bind,
      Except.bind, Bool.false_eq_true, ↓reduceIte]
    cases stk with
    | nil => cases verify <;> simp [AgreesStrict]
    | cons top tail =>
      simp only [readNumber]
      cases hr : _root_.BtcLean.Script.ScriptNum.read env.dstackMinimal 4 top with
      | none => cases verify <;> simp [AgreesStrict]
      | some n =>
        simp only [read_false_of_read hr]
        have hn : |n| < 2 ^ 31 := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hr
        simp only [clampInt32_of_abs_lt hn]
        by_cases hk : n < 0 ∨ 20 < n
        · rcases hk with hk | hk
          · cases verify <;> simp [hk, AgreesStrict]
          · have : ¬ n < 0 := by omega
            cases verify <;> simp [hk, this, AgreesStrict]
        · have hk0 : ¬ n < 0 := by omega
          have hk20 : ¬ n > 20 := by omega
          simp only [hk0, hk20, ↓reduceIte]
          by_cases hops : o + n.toNat > 201
          · have : 201 < o + n.toNat := hops
            cases verify <;> simp [hops, AgreesStrict]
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
                cases verify <;> simp [hnone, AgreesStrict]
              | cons sc tail2 =>
                have hsc : tail[n.toNat]? = some sc := by
                  rw [← List.head?_drop, hd1]; rfl
                simp only [List.getElem?_cons_succ, hsc]
                cases hr2 : _root_.BtcLean.Script.ScriptNum.read env.dstackMinimal 4 sc with
                | none => cases verify <;> simp [AgreesStrict]
                | some m =>
                  simp only [read_false_of_read hr2]
                  have hm : |m| < 2 ^ 31 :=
                    _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hr2
                  simp only [clampInt32_of_abs_lt hm]
                  have hT2 : tail.drop (n.toNat + 1) = tail2 := by
                    rw [← List.drop_drop, hd1]; rfl
                  by_cases hs1 : m < 0 ∨ n < m
                  · rcases hs1 with hs1 | hs1
                    · cases verify <;> simp [hs1, AgreesStrict]
                    · have : ¬ m < 0 := by omega
                      have h' : m > n := hs1
                      cases verify <;> simp [hs1, this, AgreesStrict]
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
                        cases verify <;> simp [hnone, AgreesStrict]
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
                          have hl := multiSigLoop_agrees_policyMinimal_of_sigLink ops env ctx
                            (code := List.foldl (fun code sig => findAndDelete code
                                (pushEncoding sig))
                              (_root_.BtcLean.Script.Interpreter.scriptCode ctx
                                ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩)
                                    (List.take m.toNat tail2))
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
                                ⟨top :: tail, a, c, o + n.toNat, p, cs, w⟩)
                                    (List.take m.toNat tail2))
                              (tail2.take m.toNat) (tail.take n.toNat) with
                          | error e =>
                            rw [hM] at hl
                            obtain ⟨e', hL⟩ := Agrees.eq_error hl
                            rw [hL]
                            cases dummy with
                            | nil => cases verify <;> simp [AgreesStrict]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify <;>
                                simp [AgreesStrict]
                          | ok b =>
                            rw [hM] at hl
                            have hL := Agrees.eq_ok hl
                            rw [hL]
                            cases dummy with
                            | nil =>
                              cases verify
                              · cases b <;> simp [hnf', AgreesStrict, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', AgreesStrict, abstractVerify_pushBool]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify
                              · cases b <;> simp [hnf', AgreesStrict, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', AgreesStrict, abstractVerify_pushBool]
                              · simp [AgreesStrict]
                              · simp [AgreesStrict]
                        | witnessV0 =>
                          have hv0' : env.witnessV0Active = true := by rw [hv0, hv]; rfl
                          simp only [hv0', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub,
                            reduceCtorEq]
                          have hl := multiSigLoop_agrees_policyMinimal_of_sigLink ops env ctx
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
                            | nil => cases verify <;> simp [AgreesStrict]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify <;>
                                simp [AgreesStrict]
                          | ok b =>
                            rw [hM] at hl
                            have hL := Agrees.eq_ok hl
                            rw [hL]
                            cases dummy with
                            | nil =>
                              cases verify
                              · cases b <;> simp [hnf', AgreesStrict, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', AgreesStrict, abstractVerify_pushBool]
                            | cons d ds =>
                              cases hsm : env.hasFlag flagStrictMultiSig <;> cases verify
                              · cases b <;> simp [hnf', AgreesStrict, pushBool, pushByteArray]
                              · cases b <;> simp [hnf', AgreesStrict, abstractVerify_pushBool]
                              · simp [AgreesStrict]
                              · simp [AgreesStrict]
                    · have hnone : tail[n.toNat + m.toNat + 1]? = none := by
                        rw [show n.toNat + m.toNat + 1 = (n.toNat + 1) + m.toNat by omega,
                          ← List.getElem?_drop, hT2]
                        exact List.getElem?_eq_none (by omega)
                      cases verify <;> simp [hk2, hnone, AgreesStrict]
            · have hnone : tail[n.toNat]? = none := List.getElem?_eq_none (by omega)
              cases verify <;> simp [hk1, hnone, AgreesStrict]

/-- With every policy bit but MINIMALDATA clear, the Go key walk agrees with
the rule's `matchSignatures`: started at the signature infos `cur` (after
the finished ones `pre`), with at most as many signatures as keys, every
info satisfying the cache invariant, and the checker link on the walk's
queries, both fail or both return the same verdict. -/
theorem multiSigLoop_agrees_policyMinimal (ops : SigOps) (env : SigEnv) (ctx : Context)
    (code : List UInt8)
    (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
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
  exact multiSigLoop_agrees_policyMinimal_of_sigLink ops env { ctx with checker := c } code hpol
    hflags hvt hv0 hc keys pre cur hgood hlen

/-- With every policy bit but MINIMALDATA clear and either value of the data
stack's minimal flag, `opcodeCheckMultiSig` (`verify = false`) and
`opcodeCheckMultiSigVerify` (`verify = true`) agree accept-only with the
rule's `checkMultiSig ctx verify`: a success of the model is the rule's
success with the same state, and a failure of the rule is a failure of the
model, under the frame links, the mode correspondence and the checker link
on the opcode's queries. -/
theorem checkMultiSig_agrees_minimal (ops : SigOps) (env : SigEnv) (ctx : Context) (s : ExecState)
    (verify : Bool) (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion) (hscript : env.script = ctx.script)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx (.checkMultiSig verify) s)) :
    AgreesStrict (if verify then checkMultiSigVerify ops env s else checkMultiSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkMultiSig ctx verify s) := by
  obtain ⟨c, hc, hagree⟩ := hlink.exists_sigLink
  rw [checkMultiSig_congr hagree]
  exact checkMultiSig_agrees_minimal_of_sigLink ops env { ctx with checker := c } s verify hpol
    hflags hmode hscript hc

end Sig
end TxscriptEngine
end Perennial
