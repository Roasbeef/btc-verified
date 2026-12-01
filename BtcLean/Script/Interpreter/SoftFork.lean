import BtcLean.Script.Interpreter.PolicyOff
import BtcLean.Script.Interpreter.VerifyFlags
import Mathlib.Tactic.Tauto

/-!
  # Every flag the interpreter reads only adds failures

  Bitcoin Core states the design rule for its flags: "the set of acceptable
  scripts under flags (A | B) is a subset of the acceptable scripts under
  flag (A)" (`src/script/interpreter.h:40-44`, v28.0). This module proves it
  for the interpreter: if a script succeeds under a flag set, it succeeds,
  with the same final state, under every smaller flag set. The interpreter
  reads the policy flags and four consensus flags (DERSIG, NULLDUMMY,
  CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY); each only guards a failure.

  The flag sets are compared as `VerifyFlags` (`⟨consensus, policy⟩`, every
  flag on in the smaller one on in the larger one). The stronger execution
  runs in the same context with its consensus flags replaced.

  Checked claims:
  * `ScriptNum.read_mono`, `readNumberWith_mono`: a numeric read that
    succeeds requiring minimality succeeds without it, with the same value.
  * `stepWith_mono`: one loop iteration.
  * `runWith_mono`, `evalStateWith_mono`, `evalWith_mono`: a whole script.
  * `eval_of_evalWith`: a script that succeeds under any policy flags
    succeeds, with the same stack, under the consensus interpreter `eval`.
  * `eval_mono`: the consensus interpreter itself is monotone in the
    consensus flags.
-/

namespace BtcLean.Script

/-- A read that succeeds requiring minimality succeeds without it, with the
same value. -/
theorem ScriptNum.read_mono {m m' : Bool} (hm : m = true → m' = true) {k : Nat}
    {bytes : List UInt8} {n : Int} (h : ScriptNum.read m' k bytes = some n) :
    ScriptNum.read m k bytes = some n := by
  rw [ScriptNum.read_eq_some_iff] at h ⊢
  exact ⟨h.1, fun h0 => h.2.1 (hm h0), h.2.2⟩

namespace Interpreter

/-- A successful bind: the first computation succeeded and the continuation
succeeded on its value. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} :
    x >>= f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [bind, Except.bind]

/-- Monotone composition: if the stronger first computation's success implies
the weaker's, and likewise for the continuations, so for the binds. -/
theorem bind_mono {ε α β : Type} {x x' : Except ε α} {f f' : α → Except ε β} {v : β}
    (hx : ∀ a, x' = .ok a → x = .ok a) (hf : ∀ a w, f' a = .ok w → f a = .ok w)
    (h : x' >>= f' = .ok v) : x >>= f = .ok v := by
  obtain ⟨a, ha, hfa⟩ := bind_eq_ok.mp h
  exact bind_eq_ok.mpr ⟨a, hx a ha, hf a v hfa⟩

/-- A numeric read that succeeds requiring minimality succeeds without it,
with the same value. -/
theorem readNumberWith_mono {m m' : Bool} (hm : m = true → m' = true) {bytes : List UInt8}
    {n : Int} (h : readNumberWith m' bytes = .ok n) : readNumberWith m bytes = .ok n := by
  unfold readNumberWith at h ⊢
  split at h
  · rename_i k hk
    cases h
    rw [ScriptNum.read_mono hm hk]
  · cases h

/-- A one-operand numeric opcode that succeeds requiring minimality succeeds
without it. -/
theorem unaryWith_mono {m m' : Bool} (hm : m = true → m' = true) {f : Int → Int}
    {s s' : ExecState} (h : unaryWith m' f s = .ok s') : unaryWith m f s = .ok s' := by
  unfold unaryWith at h ⊢
  split at h
  · cases h
  · exact bind_mono (fun _ => readNumberWith_mono hm) (fun _ _ hw => hw) h

/-- A two-operand numeric opcode that succeeds requiring minimality succeeds
without it. -/
theorem binaryWith_mono {m m' : Bool} (hm : m = true → m' = true) {f : Int → Int → Int}
    {s s' : ExecState} (h : binaryWith m' f s = .ok s') : binaryWith m f s = .ok s' := by
  unfold binaryWith at h ⊢
  split at h
  · exact bind_mono (fun _ => readNumberWith_mono hm)
      (fun _ _ hw => bind_mono (fun _ => readNumberWith_mono hm) (fun _ _ hw' => hw') hw) h
  · cases h

/-- `OP_WITHIN` that succeeds requiring minimality succeeds without it. -/
theorem withinWith_mono {m m' : Bool} (hm : m = true → m' = true) {s s' : ExecState}
    (h : withinWith m' s = .ok s') : withinWith m s = .ok s' := by
  unfold withinWith at h ⊢
  split at h
  · exact bind_mono (fun _ => readNumberWith_mono hm)
      (fun _ _ hw => bind_mono (fun _ => readNumberWith_mono hm)
        (fun _ _ hw' => bind_mono (fun _ => readNumberWith_mono hm) (fun _ _ h3 => h3) hw') hw) h
  · cases h

/-- `OP_PICK`/`OP_ROLL` that succeeds requiring minimality succeeds without
it. -/
theorem pickOrRollWith_mono {m m' : Bool} (hm : m = true → m' = true) {roll : Bool}
    {s s' : ExecState} (h : pickOrRollWith m' roll s = .ok s') :
    pickOrRollWith m roll s = .ok s' := by
  unfold pickOrRollWith at h ⊢
  split at h
  · exact bind_mono (fun _ => readNumberWith_mono hm) (fun _ _ hw => hw) h
  · cases h


/-- A signature that passes the encoding test under a flag set passes it under
every smaller one. -/
theorem checkSignatureEncodingWith_mono {p q : PolicyFlags} {c c' : Flags}
    (hle : (⟨c, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {sig : List UInt8}
    (h : checkSignatureEncodingWith q c' sig = .ok ()) :
    checkSignatureEncodingWith p c sig = .ok () := by
  have h1 := hle .strictEnc; have h2 := hle .lowS; have h3 := hle .derSig
  simp only [VerifyFlags.has] at h1 h2 h3
  unfold checkSignatureEncodingWith at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- A key that passes the encoding test under a flag set passes it under every
smaller one. -/
theorem checkPubKeyEncodingWith_mono {p q : PolicyFlags} {c c' : Flags}
    (hle : (⟨c, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {sv : SigVersion} {pubkey : List UInt8}
    (h : checkPubKeyEncodingWith q sv pubkey = .ok ()) :
    checkPubKeyEncodingWith p sv pubkey = .ok () := by
  have h1 := hle .strictEnc; have h2 := hle .witnessPubkeyType
  simp only [VerifyFlags.has] at h1 h2
  unfold checkPubKeyEncodingWith at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- For a computation with no result, success implying success is the same
for every result value. -/
theorem unit_mono {x x' : Except ScriptError Unit} (h : x' = .ok () → x = .ok ()) :
    ∀ a, x' = .ok a → x = .ok a := by
  intro a ha; cases a; exact h ha

/-- A failure guard that fires less often: if `if b' then fail else x'`
succeeds, `b` implies `b'` and `x'` succeeding implies `x` succeeding with
the same value, then `if b then fail else x` succeeds with that value. -/
theorem guard_mono {ε α : Type} {b b' : Bool} (hb : b = true → b' = true) {e : ε}
    {x x' : Except ε α} {v : α} (hx : x' = .ok v → x = .ok v)
    (h : (if b' = true then .error e else x') = .ok v) :
    (if b = true then .error e else x) = .ok v := by
  cases b' <;> cases b <;> simp_all

/-- A signature check that succeeds under a flag set succeeds, with the same
result and state, under every smaller one. -/
theorem checkSignatureWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {s : ExecState} {sig pubkey : List UInt8}
    {r : Bool × ExecState}
    (h : checkSignatureWith q { ctx with flags := c' } s sig pubkey = .ok r) :
    checkSignatureWith p ctx s sig pubkey = .ok r := by
  have hc := hle .constScriptcode; have hn := hle .nullFail
  have hd := hle .discourageUpgradablePubkeyType
  simp only [VerifyFlags.has] at hc hn hd
  rcases ctx with ⟨c, sv, chk, sc⟩
  have hcode : scriptCode ⟨c', sv, chk, sc⟩ s = scriptCode ⟨c, sv, chk, sc⟩ s := rfl
  cases sv <;> simp only [checkSignatureWith, hcode] at h ⊢
  · refine guard_mono (by simp only [Bool.and_eq_true]; tauto) (fun hw => ?_) h
    refine bind_mono (unit_mono (checkSignatureEncodingWith_mono hle)) (fun _ _ hw => ?_) hw
    refine bind_mono (unit_mono (checkPubKeyEncodingWith_mono hle)) (fun _ _ hw' => ?_) hw
    exact guard_mono (by simp only [Bool.and_eq_true]; tauto) id hw'
  · refine bind_mono (unit_mono (checkSignatureEncodingWith_mono hle)) (fun _ _ hw => ?_) h
    refine bind_mono (unit_mono (checkPubKeyEncodingWith_mono hle)) (fun _ _ hw' => ?_) hw
    exact guard_mono (by simp only [Bool.and_eq_true]; tauto) id hw'
  · split_ifs at h ⊢ <;> simp_all

/-- `OP_CHECKSIG` that succeeds under a flag set succeeds, with the same
state, under every smaller one. -/
theorem checkSigWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {verify : Bool} {s s' : ExecState}
    (h : checkSigWith q { ctx with flags := c' } verify s = .ok s') :
    checkSigWith p ctx verify s = .ok s' := by
  unfold checkSigWith at h ⊢
  split at h
  · exact bind_mono (fun _ => checkSignatureWith_mono hle) (fun _ _ hw => hw) h
  · cases h

/-- `OP_CHECKSIGADD` that succeeds under a flag set succeeds, with the same
state, under every smaller one. -/
theorem checkSigAddWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {s s' : ExecState}
    (h : checkSigAddWith q { ctx with flags := c' } s = .ok s') :
    checkSigAddWith p ctx s = .ok s' := by
  have hm := hle .minimalData
  simp only [VerifyFlags.has] at hm
  rcases ctx with ⟨c, sv, chk, sc⟩
  cases sv
  · cases h
  · cases h
  · unfold checkSigAddWith at h ⊢
    simp only [ne_eq, not_true_eq_false, ite_false] at h ⊢
    split at h
    · exact bind_mono (fun _ => readNumberWith_mono hm)
        (fun _ _ hw => bind_mono (fun _ => checkSignatureWith_mono hle) (fun _ _ hw' => hw') hw) h
    · cases h

/-- The `OP_CHECKMULTISIG` walk that succeeds under a flag set succeeds, with
the same verdict, under every smaller one. -/
theorem matchSignaturesWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {code : List UInt8}
    {sigs keys : List (List UInt8)} {b : Bool}
    (h : matchSignaturesWith q { ctx with flags := c' } code sigs keys = .ok b) :
    matchSignaturesWith p ctx code sigs keys = .ok b := by
  induction keys generalizing sigs b with
  | nil => cases sigs <;> exact h
  | cons key keys ih =>
    cases sigs with
    | nil => exact h
    | cons sig sigs =>
      simp only [matchSignaturesWith] at h ⊢
      refine bind_mono (unit_mono (checkSignatureEncodingWith_mono hle)) (fun _ _ hw => ?_) h
      refine bind_mono (unit_mono (checkPubKeyEncodingWith_mono hle)) (fun _ _ hw' => ?_) hw
      split_ifs at hw' ⊢ <;> first | exact hw' | exact ih hw'

/-- Deleting the signatures without CONST_SCRIPTCODE succeeds, with the same
script code, whenever it succeeds with it. -/
theorem deleteSignatures_mono {m m' : Bool} (hm : m = true → m' = true) {code : List UInt8}
    {sigs : List (List UInt8)} {r : List UInt8} (h : deleteSignatures m' code sigs = .ok r) :
    deleteSignatures m code sigs = .ok r := by
  induction sigs generalizing code with
  | nil => exact h
  | cons sig sigs ih =>
    simp only [deleteSignatures] at h ⊢
    exact guard_mono (by simp only [Bool.and_eq_true]; tauto) ih h

/-- `OP_CHECKMULTISIG` that succeeds under a flag set succeeds, with the same
state, under every smaller one. -/
theorem checkMultiSigWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {verify : Bool} {s s' : ExecState}
    (h : checkMultiSigWith q { ctx with flags := c' } verify s = .ok s') :
    checkMultiSigWith p ctx verify s = .ok s' := by
  have hm := hle .minimalData; have hc := hle .constScriptcode; have hn := hle .nullFail
  have hd := hle .nullDummy
  simp only [VerifyFlags.has] at hm hc hn hd
  rcases ctx with ⟨c, sv, chk, sc⟩
  have hcode : ∀ s, scriptCode ⟨c', sv, chk, sc⟩ s = scriptCode ⟨c, sv, chk, sc⟩ s := fun _ => rfl
  cases sv
  rotate_left 2
  · cases h
  all_goals
    unfold checkMultiSigWith at h ⊢
    simp only [reduceCtorEq, ite_false, hcode] at h ⊢
    split at h
    · cases h
    · refine bind_mono (fun _ => readNumberWith_mono hm) (fun k _ hw => ?_) h
      by_cases g1 : k < 0 ∨ 20 < k
      · simp only [g1, ite_true] at hw; cases hw
      simp only [g1, ite_false] at hw ⊢
      by_cases g2 : 201 < s.opCount + k.toNat
      · simp only [g2, ite_true] at hw; cases hw
      simp only [g2, ite_false] at hw ⊢
      split at hw
      · cases hw
      · rename_i item hitem
        try rw [hitem]
        refine bind_mono (fun _ => readNumberWith_mono hm) (fun m _ hw2 => ?_) hw
        by_cases g3 : m < 0 ∨ k < m
        · simp only [g3, ite_true] at hw2; cases hw2
        simp only [g3, ite_false] at hw2 ⊢
        split at hw2
        · cases hw2
        · rename_i dummy hdummy
          try rw [hdummy]
          refine bind_mono (fun _ => ?_) (fun _ _ h3 => ?_) hw2
          · first | exact deleteSignatures_mono hc | exact id
          · refine bind_mono (fun _ => matchSignaturesWith_mono hle) (fun _ _ h4 => ?_) h3
            refine guard_mono (by simp only [Bool.and_eq_true]; tauto) (fun h5 => ?_) h4
            exact guard_mono (by simp only [Bool.and_eq_true]; tauto) id h5

/-- A conditional opcode that succeeds under a flag set succeeds, with the same
state, under every smaller one. -/
theorem conditionalWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {op : Opcode} {executing : Bool}
    {s s' : ExecState} (h : conditionalWith q { ctx with flags := c' } op executing s = .ok s') :
    conditionalWith p ctx op executing s = .ok s' := by
  have hi := hle .minimalIf
  simp only [VerifyFlags.has] at hi
  rcases ctx with ⟨c, sv, chk, sc⟩
  unfold conditionalWith at h ⊢
  cases op <;> try exact h
  cases executing
  · exact h
  · simp only [ite_true] at h ⊢
    cases hs : s.stack with
    | nil => simp [hs] at h
    | cons top rest =>
      simp only [hs] at h ⊢
      split_ifs at h ⊢ <;> simp_all

/-- `OP_CHECKLOCKTIMEVERIFY` that succeeds under a flag set succeeds, with the
same state, under every smaller one (without BIP65 it is a no-op). -/
theorem checkLockTimeVerifyWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {s s' : ExecState}
    (h : checkLockTimeVerifyWith q { ctx with flags := c' } s = .ok s') :
    checkLockTimeVerifyWith p ctx s = .ok s' := by
  have hm := hle .minimalData; have hf := hle .checkLockTimeVerify
  simp only [VerifyFlags.has] at hm hf
  unfold checkLockTimeVerifyWith at h ⊢
  have hs : s' = s := by
    revert h
    split
    · intro h; cases h; rfl
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · split_ifs <;> intro h <;> cases h; rfl
  subst hs
  by_cases hp : ctx.flags.checkLockTimeVerify = true
  · have hq := hf hp
    simp only [hp, hq, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · cases h
    · rename_i top rest hst
      try simp only [hst]
      split at h
      · cases h
      · rename_i n hn
        rw [ScriptNum.read_mono hm hn]
        exact h
  · simp [hp]

/-- `OP_CHECKSEQUENCEVERIFY` that succeeds under a flag set succeeds, with the
same state, under every smaller one (without BIP112 it is a no-op). -/
theorem checkSequenceVerifyWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {s s' : ExecState}
    (h : checkSequenceVerifyWith q { ctx with flags := c' } s = .ok s') :
    checkSequenceVerifyWith p ctx s = .ok s' := by
  have hm := hle .minimalData; have hf := hle .checkSequenceVerify
  simp only [VerifyFlags.has] at hm hf
  unfold checkSequenceVerifyWith at h ⊢
  have hs : s' = s := by
    revert h
    split
    · intro h; cases h; rfl
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · split_ifs <;> intro h <;> cases h <;> rfl
  subst hs
  by_cases hp : ctx.flags.checkSequenceVerify = true
  · have hq := hf hp
    simp only [hp, hq, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · cases h
    · rename_i top rest hst
      try simp only [hst]
      split at h
      · cases h
      · rename_i n hn
        rw [ScriptNum.read_mono hm hn]
        exact h
  · simp [hp]

/-- An executed opcode that succeeds under a flag set succeeds, with the same
state, under every smaller one. -/
theorem executeWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {data : List UInt8} {nextByte : Nat}
    {op : Opcode} {s s' : ExecState}
    (h : executeWith q { ctx with flags := c' } data nextByte op s = .ok s') :
    executeWith p ctx data nextByte op s = .ok s' := by
  have hm := hle .minimalData; have hn := hle .discourageUpgradableNops
  simp only [VerifyFlags.has] at hm hn
  cases op <;> simp only [executeWith] at h ⊢ <;>
    first
    | exact h
    | exact unaryWith_mono hm h
    | exact binaryWith_mono hm h
    | exact withinWith_mono hm h
    | exact pickOrRollWith_mono hm h
    | exact checkSigWith_mono hle h
    | exact checkMultiSigWith_mono hle h
    | exact checkSigAddWith_mono hle h
    | exact checkLockTimeVerifyWith_mono hle h
    | exact checkSequenceVerifyWith_mono hle h
    | exact conditionalWith_mono hle h
    | exact bind_mono (fun _ => binaryWith_mono hm) (fun _ _ hw => hw) h
    | exact guard_mono hn id h

/-- One loop iteration before the stack-size check that succeeds under a flag
set succeeds, with the same state, under every smaller one. -/
theorem dispatchWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {token : Token} {nextByte : Nat}
    {s s' : ExecState} (h : dispatchWith q { ctx with flags := c' } token nextByte s = .ok s') :
    dispatchWith p ctx token nextByte s = .ok s' := by
  have hm := hle .minimalData; have hc := hle .constScriptcode
  simp only [VerifyFlags.has] at hm hc
  unfold dispatchWith at h ⊢
  by_cases g : 520 < token.data.length
  · simp [g] at h
  simp only [g, ite_false] at h ⊢
  refine bind_mono (fun _ h' => h') (fun s1 w hw => ?_) h
  refine guard_mono id (fun hw => ?_) hw
  refine guard_mono (by simp only [Bool.and_eq_true]; tauto) (fun hw => ?_) hw
  split at hw
  · rename_i hall
    simp only [hall, ite_true]
    exact guard_mono (by simp only [Bool.and_eq_true]; tauto) (executeWith_mono hle) hw
  · rename_i hall
    simp only [hall, Bool.false_eq_true, ite_false]
    split at hw
    · rename_i hcond
      simp only [hcond, ite_true]
      exact conditionalWith_mono hle hw
    · rename_i hcond
      simp only [hcond, Bool.false_eq_true, ite_false]
      exact hw

/-- One loop iteration that succeeds under a flag set succeeds, with the same
state, under every smaller one. -/
theorem stepWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {token : Token} {nextByte : Nat}
    {s s' : ExecState} (h : stepWith q { ctx with flags := c' } token nextByte s = .ok s') :
    stepWith p ctx token nextByte s = .ok s' :=
  bind_mono (fun _ => dispatchWith_mono hle) (fun _ _ hw => hw) h

/-- Running the rest of a script successfully under a flag set runs it
successfully, to the same final state, under every smaller one. -/
theorem runWith_mono {p q : PolicyFlags} {ctx : Context} {c' : Flags}
    (hle : (⟨ctx.flags, p⟩ : VerifyFlags) ≤ ⟨c', q⟩) {rest : List UInt8} {s s' : ExecState}
    (h : runWith q { ctx with flags := c' } rest s = .ok s') : runWith p ctx rest s = .ok s' := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil => rw [runWith_nil] at h ⊢; exact h
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => rw [runWith_cons_of_read_none s hr] at h; cases h
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [runWith_cons_of_read s hr] at h ⊢
        split at h
        · cases h
        · rename_i next hnext
          rw [stepWith_mono hle hnext]
          exact ih _ (hn ▸ Token.read_progress hr) h rfl

end Interpreter

/-- A script that succeeds under a flag set succeeds, with the same final
state, under every smaller one. -/
theorem evalStateWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)} {s : ExecState}
    (h : evalStateWith q flags' sigVersion checker validationWeight script stack = .ok s) :
    evalStateWith p flags sigVersion checker validationWeight script stack = .ok s := by
  unfold evalStateWith at h ⊢
  split at h
  · cases h
  · split
    · rename_i g g'; exact absurd g' g
    · exact Interpreter.runWith_mono (ctx := ⟨flags, sigVersion, checker, script⟩) hle h

/-- A script that succeeds under a flag set succeeds, with the same final
stack, under every smaller one: the interpreter's flags only add failures. -/
theorem evalWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack final : List (List UInt8)}
    (h : evalWith q flags' sigVersion checker validationWeight script stack = .ok final) :
    evalWith p flags sigVersion checker validationWeight script stack = .ok final := by
  unfold evalWith at h ⊢
  cases hs : evalStateWith q flags' sigVersion checker validationWeight script stack with
  | error e => rw [hs] at h; cases h
  | ok s => rw [hs] at h; rw [evalStateWith_mono hle hs]; exact h

/-- A script that succeeds under any policy flags succeeds, with the same
final stack, under the consensus interpreter `eval`. -/
theorem eval_of_evalWith {p : PolicyFlags} {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack final : List (List UInt8)}
    (h : evalWith p flags sigVersion checker validationWeight script stack = .ok final) :
    eval flags sigVersion checker validationWeight script stack = .ok final := by
  rw [← evalWith_none]
  exact evalWith_mono (VerifyFlags.ofConsensus_le flags p) h

/-- The consensus interpreter is monotone in its flags: a script that succeeds
under a set of consensus flags succeeds, with the same final stack, under
every smaller set. -/
theorem eval_mono {flags flags' : Flags}
    (hle : VerifyFlags.ofConsensus flags ≤ VerifyFlags.ofConsensus flags')
    {sigVersion : SigVersion} {checker : SignatureChecker} {validationWeight : Int}
    {script : List UInt8} {stack final : List (List UInt8)}
    (h : eval flags' sigVersion checker validationWeight script stack = .ok final) :
    eval flags sigVersion checker validationWeight script stack = .ok final := by
  rw [← evalWith_none] at h ⊢
  exact evalWith_mono hle h

end BtcLean.Script
