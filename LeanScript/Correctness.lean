import LeanScript.CondRun
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Correctness of compiled tapscript leaves

  The main theorem, for any primitive family satisfying the `Primitive`
  interface: a well-formed `.bool` condition, compiled for tapscript, is
  accepted by `executeWitnessScript` (BIP342 `ExecuteWitnessScript`: the
  `OP_SUCCESSx` pre-scan, the initial 1,000-element and 520-byte limits, the
  script run, and the clean-stack and truth checks) on a witness stack
  exactly when the condition evaluates to true on that stack.

  Side conditions, all explicit: CLTV and CSV active; the validation weight
  at least the witness's byte length (`verifyTaproot` gives the serialized
  size plus 50, which is more); every signature the checker accepts between
  50 and 520 bytes (BIP340 signatures are 64 or 65); and room on the stack
  for the condition's peak above the witness (only needed for acceptance;
  without it a run may hit the 1,000-element limit).

  Checked claims:
  * `Cond.tokens_direct`, `Cond.compile_tokenizes`: compiled scripts read
    back token by token to the end and contain no `OP_SUCCESSx` or
    `OP_CODESEPARATOR`.
  * `Cond.size_eq_compile_length`: the computed size is the compiled length.
  * `Cond.executeWitnessScript_iff`: the main theorem.
  * `Cond.holds_of_accepted`: an accepted witness makes the condition hold
    for the offer it makes, with no side condition beyond CLTV/CSV and
    signature sizes.
  * `Cond.accepted_of_satisfy`: what the satisfier returns is accepted.
  * `Cond.accepted_of_holds`: when the condition holds for the material's
    offer, the satisfier returns an accepted witness.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

namespace Cond

variable {P : Out → Type} (L : Primitive P)

private theorem combinator_tokens :
    ∀ b ∈ [(0x63 : UInt8), 0x67, 0x68, 0x51, 0x69],
      tokenIsDirect (opToken b) = true ∧ isOpSuccess (opToken b).opcode = false ∧
        (opToken b).opcode ≠ 0xab := by
  decide

/-- Every token of a well-formed tapscript condition is a direct token, not
`OP_SUCCESSx` and not `OP_CODESEPARATOR`. -/
theorem tokens_direct {o : Out} (c : Cond P o) (hwf : wellFormed L .tapscript c = true) :
    ∀ t ∈ tokens L .tapscript c,
      tokenIsDirect t = true ∧ isOpSuccess t.opcode = false ∧ t.opcode ≠ 0xab := by
  have plain {t : Token} (h : tokenIsPlain t = true) :
      tokenIsDirect t = true ∧ isOpSuccess t.opcode = false ∧ t.opcode ≠ 0xab := by
    simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩
  induction c with
  | prim p => exact fun t ht => plain (L.tokens_plain p hwf t ht)
  | andThen a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    intro t ht
    simp only [tokens, List.mem_append] at ht
    exact ht.elim (iha hwf.1 t) (ihc hwf.2 t)
  | orIf a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    intro t ht
    simp only [tokens, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ht | rfl | ht | rfl
    · exact combinator_tokens _ (by simp)
    · exact iha hwf.1 t ht
    · exact combinator_tokens _ (by simp)
    · exact ihc hwf.2 t ht
    · exact combinator_tokens _ (by simp)
  | cast a ih =>
    intro t ht
    simp only [tokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl
    · exact ih hwf t ht
    · exact combinator_tokens _ (by simp)
  | verify a ih =>
    intro t ht
    simp only [tokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl
    · exact ih hwf t ht
    · exact combinator_tokens _ (by simp)

/-- A compiled well-formed tapscript condition tokenizes to the end: reading
tokens from its bytes yields exactly its token list. -/
theorem compile_tokenizes {o : Out} (c : Cond P o) (hwf : wellFormed L .tapscript c = true) :
    OpSuccessScan.scan (compile L .tapscript c) = .exhausted :=
  scan_encodeTokens fun t ht => ⟨(tokens_direct L c hwf t ht).1, (tokens_direct L c hwf t ht).2.1⟩

/-- The computed size of a condition is the length of its compiled script. -/
theorem size_eq_compile_length (b : Backend) {o : Out} (c : Cond P o) :
    size L b c = (compile L b c).length :=
  size_eq_length L b c

private theorem accepted_core (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker} {weight : Int}
    {w : List (List UInt8)} :
    (executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w = .ok () →
      Eval L (Env.tapscript checker) c w true) ∧
    ((Env.tapscript checker).SignatureSize → w.length + peak L c ≤ 1000 →
      (weightOf w : Int) ≤ weight → Eval L (Env.tapscript checker) c w true →
      executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w =
        .ok ()) := by
  set ctx : Context := ⟨flags, .tapscript, checker, compile L .tapscript c⟩
  have hctx : TapContext ctx := ⟨rfl, hcltv, hcsv⟩
  have hready : Ready (ExecState.initial w weight) := ⟨rfl, rfl⟩
  have hscan := compile_tokenizes L c hwf
  have hrun : ∀ s, run ctx (compile L .tapscript c) s =
      match runTokens ctx (tokens L .tapscript c) s with
      | .ok s' => run ctx [] s'
      | .error e => .error e := fun s => by
    have := run_encodeTokens ctx (ts := tokens L .tapscript c)
      (fun t ht => ⟨(tokens_direct L c hwf t ht).1, (tokens_direct L c hwf t ht).2.2⟩) [] s
    rw [List.append_nil] at this
    exact this
  have heval : eval flags .tapscript checker weight (compile L .tapscript c) w =
      (match runTokens ctx (tokens L .tapscript c) (ExecState.initial w weight) with
      | .ok s' => run ctx [] s'
      | .error e => .error e).map (fun s : ExecState => s.stack) := by
    simp only [eval, evalState, SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true,
      ite_false]
    rw [hrun]
  unfold executeWitnessScript
  simp only [hscan, reduceCtorEq, and_false, ite_false, true_and]
  refine ⟨fun h => ?_, fun henv hroom hweight hev => ?_⟩
  · split at h
    · cases h
    rename_i hsize
    split at h
    · cases h
    rw [heval] at h
    split at h
    · cases h
    · rename_i top hres
      split at h
      · rename_i htop
        cases hr : runTokens ctx (tokens L .tapscript c) (ExecState.initial w weight) with
        | error e => rw [hr] at hres; cases hres
        | ok s' =>
          rw [hr] at hres
          simp only [run_nil] at hres
          split at hres
          · simp only [Except.map, Except.ok.injEq] at hres
            obtain ⟨w', rest, v, hw, hev, st, -, -⟩ := run_sound L hctx c hwf hready
              (by simp [ExecState.initial]; omega) hr
            rw [hres, Out.push] at st
            simp only [List.singleton_append, List.cons.injEq] at st
            obtain ⟨rfl, rfl⟩ := st
            simp only [ExecState.initial, List.append_nil] at hw
            subst hw
            cases v
            · simp [encodeBool, castToBool] at htop
            · exact hev
          · cases hres
      · cases h
    · cases h
  · have hsize := eval_size L (Env.tapscript checker) rfl henv c hev
    have h1000 : ¬ (1000 < w.length) := by omega
    have h520 : (w.any fun element => decide (520 < element.length)) = false := by
      simp only [List.any_eq_false, decide_eq_true_eq, not_lt]
      exact hsize
    simp only [h1000, h520, Bool.false_eq_true, ite_false]
    obtain ⟨s', hr, f, st, -⟩ := run_complete L hctx henv c hwf hev hready
      (rest := []) (by simp [ExecState.initial]) (by simp [ExecState.initial]; omega)
      (by simpa [ExecState.initial] using hweight)
    rw [heval, hr]
    have hcond : s'.conditions = [] := f.2.1
    simp [run_nil, hcond, Except.map, st, Out.push, encodeBool, castToBool]

/-- An accepted witness stack (top first) for a well-formed `.bool`
condition compiled for tapscript, with CLTV and CSV active, is one on which
the condition evaluates to true. No resource side condition is needed. -/
theorem eval_of_accepted (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker} {weight : Int}
    {w : List (List UInt8)}
    (h : executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w = .ok ()) :
    Eval L (Env.tapscript checker) c w true :=
  (accepted_core L c hwf hcltv hcsv).1 h

/-- A witness stack (top first) on which a well-formed `.bool` condition
evaluates to true is accepted by `ExecuteWitnessScript` on the compiled
tapscript, given CLTV and CSV, accepted signatures of 50 to 520 bytes, room
for the condition's peak above the witness, and validation weight at least
the witness's byte length. -/
theorem accepted_of_eval (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker}
    (henv : (Env.tapscript checker).SignatureSize) {weight : Int} {w : List (List UInt8)}
    (hroom : w.length + peak L c ≤ 1000) (hweight : (weightOf w : Int) ≤ weight)
    (hev : Eval L (Env.tapscript checker) c w true) :
    executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w = .ok () :=
  (accepted_core L c hwf hcltv hcsv).2 henv hroom hweight hev

/-- **Correctness of compiled tapscript leaves.** For a well-formed `.bool`
condition compiled for tapscript, with CLTV and CSV active, every
signature the checker accepts between 50 and 520 bytes, room on the stack
for the condition's peak above the witness, and validation weight at least
the witness's byte length, `ExecuteWitnessScript` accepts the witness stack
(top first) exactly when the condition evaluates to true on it. -/
theorem executeWitnessScript_iff (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker}
    (henv : (Env.tapscript checker).SignatureSize) {weight : Int} {w : List (List UInt8)}
    (hroom : w.length + peak L c ≤ 1000) (hweight : (weightOf w : Int) ≤ weight) :
    executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w = .ok () ↔
      Eval L (Env.tapscript checker) c w true :=
  ⟨eval_of_accepted L c hwf hcltv hcsv, accepted_of_eval L c hwf hcltv hcsv henv hroom hweight⟩

/-- An accepted witness stack makes the condition hold for the offer it
makes: every key the condition needs has a non-empty accepted signature on
the stack, every hash it needs has a preimage there, and every lock time it
needs is satisfied by the spend. -/
theorem holds_of_accepted (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker} {weight : Int}
    {w : List (List UInt8)}
    (h : executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w = .ok ()) :
    Holds L (Offer.ofWitness (Env.tapscript checker) w) c :=
  eval_holds L _ c (eval_of_accepted L c hwf hcltv hcsv h)

/-- What the satisfier returns is accepted, given CLTV and CSV, accepted
signatures of 50 to 520 bytes, room for the condition's peak above it, and
validation weight at least its byte length. -/
theorem accepted_of_satisfy (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker}
    (henv : (Env.tapscript checker).SignatureSize) {weight : Int} {m : Material}
    {w : List (List UInt8)} (hsat : satisfy L (Env.tapscript checker) m c = some w)
    (hroom : w.length + peak L c ≤ 1000) (hweight : (weightOf w : Int) ≤ weight) :
    executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w = .ok () :=
  accepted_of_eval L c hwf hcltv hcsv henv hroom hweight (satisfy_sound L _ m c hsat)

/-- When the condition holds for the offer the material makes, the satisfier
returns a witness stack, and that stack is accepted given the same resource
conditions as `accepted_of_satisfy`. -/
theorem accepted_of_holds (c : Cond P .bool) (hwf : wellFormed L .tapscript c = true)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) {checker : SignatureChecker}
    (henv : (Env.tapscript checker).SignatureSize) {weight : Int} {m : Material}
    (hholds : Holds L (Offer.ofMaterial (Env.tapscript checker) m) c) :
    ∃ w, satisfy L (Env.tapscript checker) m c = some w ∧
      (w.length + peak L c ≤ 1000 → (weightOf w : Int) ≤ weight →
        executeWitnessScript flags .tapscript checker weight (compile L .tapscript c) w =
          .ok ()) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (satisfy_complete L _ m c hholds)
  exact ⟨w, hw, fun hroom hweight =>
    accepted_of_satisfy L c hwf hcltv hcsv henv hw hroom hweight⟩

end Cond

end LeanScript
