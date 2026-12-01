import Txscript.Engine.Setup.WitnessProgramOutcome
import Txscript.Engine.Setup.WitnessParse
import Txscript.Engine.Setup.NewEngineRule
import Txscript.Taproot.Commitment
import Txscript.Tokenizer.OpSuccess

/-!
  # `verifyWitnessProgram` in the Lean rule's vocabulary

  `goWitnessOutcome` is the fork's `Engine.verifyWitnessProgram` (`engine.go`,
  fork commit `9c971df`) read as a pure function of what it inspects, in Go's
  order of checks and with the three DISCOURAGE policy flags off: the TAPROOT
  flag, the witness version and program, whether the program came from a
  P2SH redeem script, the witness (bottom element first), the data stack the
  previous script left (top first), and the key-path verdict `keyOk`. Each
  test is stated with the rule's functions: `Sha256.sha256`,
  `Token.tokenize` (`checkScriptParses`), `Taproot.annex?`/`stripAnnex`
  (`isAnnexedWitness`, `extractAnnex`), `parseFieldsSpec` and `tweakPubKey`
  (the Taproot triples), `OpSuccessScan.scan` (`ScriptHasOpSuccess`),
  `witnessSerializedSize` (`TxWitness.SerializeSize`), and the element limits
  the method checks on the stack it sets up (`elementsOk`). On the Taproot
  script path the OP_SUCCESSx scan runs only for the base leaf version
  `0xc0`, as in the fork since `9c971df`; a script of any other leaf version
  succeeds unscanned, as in the rule's `verifyTaproot`.

  `verifyWitnessProgram_of_outcome` links every outcome to the rule's
  `verifyWitnessProgram` (`Spend/WitnessProgram.lean`), given that `keyOk` is
  the rule's `checkSchnorrSignature` with the witness's annex and no
  extension (`keySpendVerdict_eq` gives that for the fork's key path): a
  rejection is a rule failure; `accept`, `succeed` and `keepBottom` are rule
  successes; `run` is the rule's result once the script runs
  (`runWitnessScript`: `eval`, then exactly one true element), under
  `SigVersion.witnessV0` for witness v0 and `SigVersion.tapscript` with the
  annex, the tapleaf hash and the weight `witnessSerializedSize witness + 50`
  for tapscript. `rejectStack` is paired with the rule's `verifyWitnessProgram`
  returning `ok`; `rejectStack_cases` states the data-stack condition under
  which the method returns it.

  Checked claims:
  * `scan_ne_malformed_of_tokenize`: a script that tokenizes is not
    `malformed` for the OP_SUCCESSx scan.
  * `executeWitnessScript_of_checks`: with the scan neither `found` nor
    `malformed` in tapscript and the element limits met,
    `executeWitnessScript` is `runWitnessScript`.
  * `executeWitnessScript_error_of_eval`: when `eval` fails on every stack
    (and, in tapscript, the scan does not find an OP_SUCCESSx),
    `executeWitnessScript` fails.
  * `executeWitnessScript_error_of_elements`: when the element limits fail
    (and, in tapscript, the scan does not find an OP_SUCCESSx),
    `executeWitnessScript` fails.
  * `verifyWitnessProgram_of_outcome`: the link above.
  * `of_elementsOk`, `of_not_elementsOk`, `elementsOk_of_le`,
    `elementsOk_false_of_mem`: what `elementsOk` says.
  * `rejectStack_cases`: `rejectStack` happens only for a version or length
    without rules (or a P2SH-nested Taproot program) whose data stack is
    empty, has a false top, or, under version 1, a bottom element over 520
    bytes.
-/

namespace Perennial.TxscriptEngine.Setup
open _root_.BtcLean _root_.BtcLean.Script
open Perennial.TxscriptTaproot (parseFieldsSpec goScriptPath_iff)

/-- The element limits checked on the stack a witness program sets up: for
witness versions 0 and 1 no element over 520 bytes, and for version 1 at most
1,000 elements. -/
def elementsOk (v : Nat) (stack : List (List UInt8)) : Bool :=
  !(decide (v ≤ 1) && ((decide (v = 1) && decide (1000 < stack.length)) ||
    stack.any (fun e => decide (520 < e.length))))

/-- The rule's result once a witness script runs: `eval`, then exactly one
element left, which must be true. -/
def runWitnessScript (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    Except SpendError Unit :=
  match eval flags sigVersion checker validationWeight script stack with
  | .error e => .error (.script e)
  | .ok [top] => if castToBool top then .ok () else .error .evalFalse
  | .ok _ => .error .cleanStack

/-- `verifyWitnessProgram` (module header) in Go's order, with the
DISCOURAGE flags off: the TAPROOT flag, version, program, P2SH bit, witness
(bottom first), data stack (top first) and key-path verdict decide the
outcome. -/
def goWitnessOutcome (taproot : Bool) (v : Nat) (p : List UInt8) (b16 : Bool)
    (wit stack : List (List UInt8)) (keyOk : List UInt8 → Bool) : WitnessOutcome :=
  if v = 0 then
    if p.length = 20 then
      if wit.length = 2 then
        if (Token.tokenize (goPayToPubKeyHash p)).isNone then .reject
        else if elementsOk 0 wit.reverse then .run (goPayToPubKeyHash p) wit.reverse none
        else .reject
      else .reject
    else if p.length = 32 then
      match wit.getLast? with
      | none => .reject
      | some s =>
        if 10000 < s.length then .reject
        else if Sha256.sha256 s ≠ p then .reject
        else if (Token.tokenize s).isNone then .reject
        else if elementsOk 0 wit.dropLast.reverse then .run s wit.dropLast.reverse none
        else .reject
    else .reject
  else if v = 1 ∧ p.length = 32 ∧ b16 = false then
    if taproot = false then .accept
    else if wit = [] then .reject
    else
      match (Taproot.stripAnnex wit).reverse with
      | [] => .reject
      | [sig] => if keyOk sig then .succeed (Taproot.annex? wit) else .reject
      | control :: script :: inputs =>
        match parseFieldsSpec control with
        | none => .reject
        | some cb =>
          if Taproot.tweakPubKey cb.internalKey (cb.merkleRoot script) ≠
              some (cb.outputKeyOddY, p) then .reject
          else if cb.leafVersion = tapscriptLeafVersion ∧ OpSuccessScan.scan script = .found then
            .succeed (Taproot.annex? wit)
          else if cb.leafVersion ≠ tapscriptLeafVersion then .succeed (Taproot.annex? wit)
          else if (Token.tokenize script).isNone then .reject
          else if elementsOk 1 inputs then
            .run script inputs (some (Taproot.annex? wit,
              Taproot.tapLeafHash tapscriptLeafVersion script, witnessSerializedSize wit + 50))
          else .reject
  else
    match stack with
    | [] => .rejectStack
    | top :: _ =>
      if castToBool top then
        if v = 1 ∧ 520 < (stack.getLast?.getD []).length then .rejectStack
        else .keepBottom (stack.getLast?.getD [])
      else .rejectStack

/-- A script that tokenizes is not `malformed` for the OP_SUCCESSx scan. -/
theorem scan_ne_malformed_of_tokenize (script : List UInt8)
    (h : (Token.tokenize script).isSome) : OpSuccessScan.scan script ≠ .malformed := by
  induction hn : script.length using Nat.strong_induction_on generalizing script with
  | _ n ih =>
    match script, h with
    | [], _ => rw [OpSuccessScan.scan]; decide
    | op :: tail, h =>
      rw [TxscriptTokenizer.scan_cons]
      rw [Token.tokenize_cons] at h
      split
      · decide
      · split at h
        · simp at h
        · rename_i t rest hread
          rw [hread]
          simp only [Option.isSome_map] at h
          exact ih rest.length (by rw [← hn]; exact Token.read_progress hread) rest h rfl

/-- With the scan neither `found` nor `malformed` in tapscript and the
element limits met, `executeWitnessScript` is `runWitnessScript`. -/
theorem executeWitnessScript_of_checks (flags : Flags) (sv : SigVersion)
    (checker : SignatureChecker) (w : Int) (script : List UInt8) (stack : List (List UInt8))
    (hscan : sv = .tapscript → OpSuccessScan.scan script ≠ .found ∧
      OpSuccessScan.scan script ≠ .malformed ∧ stack.length ≤ 1000)
    (helem : ∀ e ∈ stack, e.length ≤ 520) :
    executeWitnessScript flags sv checker w script stack =
      runWitnessScript flags sv checker w script stack := by
  unfold executeWitnessScript runWitnessScript
  have h1 : ¬ (sv = .tapscript ∧ OpSuccessScan.scan script = .found) :=
    fun h => (hscan h.1).1 h.2
  have h2 : ¬ (sv = .tapscript ∧ OpSuccessScan.scan script = .malformed) :=
    fun h => (hscan h.1).2.1 h.2
  have h3 : ¬ (sv = .tapscript ∧ 1000 < stack.length) :=
    fun h => by have := (hscan h.1).2.2; omega
  have h4 : stack.any (fun element => 520 < element.length) = false := by
    rw [List.any_eq_false]
    intro e he
    have := helem e he
    simp only [decide_eq_true_eq]
    omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, h4]
  rfl

/-- When `eval` fails on every stack and, in tapscript, the scan does not
find an OP_SUCCESSx, `executeWitnessScript` fails. -/
theorem executeWitnessScript_error_of_eval (flags : Flags) (sv : SigVersion)
    (checker : SignatureChecker) (w : Int) (script : List UInt8) (stack : List (List UInt8))
    (hscan : sv = .tapscript → OpSuccessScan.scan script ≠ .found)
    (heval : ∃ e, eval flags sv checker w script stack = .error e) :
    ∃ e, executeWitnessScript flags sv checker w script stack = .error e := by
  unfold executeWitnessScript
  have h1 : ¬ (sv = .tapscript ∧ OpSuccessScan.scan script = .found) :=
    fun h => hscan h.1 h.2
  rw [ite_eq_right h1]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := heval
  rw [he]
  exact ⟨_, rfl⟩

/-- When the element limits fail and, in tapscript, the scan does not find
an OP_SUCCESSx, `executeWitnessScript` fails. -/
theorem executeWitnessScript_error_of_elements (flags : Flags) (sv : SigVersion)
    (checker : SignatureChecker) (w : Int) (script : List UInt8) (stack : List (List UInt8))
    (hscan : sv = .tapscript → OpSuccessScan.scan script ≠ .found)
    (hbad : (sv = .tapscript ∧ 1000 < stack.length) ∨ ∃ e ∈ stack, 520 < e.length) :
    ∃ e, executeWitnessScript flags sv checker w script stack = .error e := by
  unfold executeWitnessScript
  have h1 : ¬ (sv = .tapscript ∧ OpSuccessScan.scan script = .found) :=
    fun h => hscan h.1 h.2
  rw [ite_eq_right h1]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  rename_i h3
  rcases hbad with hbad | ⟨e, he, hl⟩
  · exact absurd hbad h3
  have h4 : stack.any (fun element => 520 < element.length) = true :=
    List.any_eq_true.mpr ⟨e, he, by simpa using hl⟩
  rw [h4]
  exact ⟨_, rfl⟩

/-- Elements a stack passes `elementsOk` with are at most 520 bytes, and under
version 1 there are at most 1,000 of them. -/
theorem of_elementsOk {v : Nat} {stack : List (List UInt8)} (hv : v ≤ 1)
    (h : elementsOk v stack = true) :
    (v = 1 → stack.length ≤ 1000) ∧ ∀ e ∈ stack, e.length ≤ 520 := by
  unfold elementsOk at h
  simp only [hv, decide_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false, not_lt] at h
  refine ⟨fun h1 => ?_, fun e he => by have := h.2 e he; simpa using this⟩
  rcases h.1 with h' | h'
  · exact absurd h1 h'
  · exact h'

/-- A stack failing `elementsOk` under version `v ≤ 1` has an element over 520
bytes, or more than 1,000 elements under version 1. -/
theorem of_not_elementsOk {v : Nat} {stack : List (List UInt8)} (hv : v ≤ 1)
    (h : elementsOk v stack = false) :
    (v = 1 ∧ 1000 < stack.length) ∨ ∃ e ∈ stack, 520 < e.length := by
  unfold elementsOk at h
  simp only [hv, decide_true, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  exact h

/-- A stack with no element over 520 bytes, and under version 1 at most
1,000 elements, passes `elementsOk`. -/
theorem elementsOk_of_le {v : Nat} {stack : List (List UInt8)}
    (h1 : v = 1 → stack.length ≤ 1000) (h2 : ∀ e ∈ stack, e.length ≤ 520) :
    elementsOk v stack = true := by
  by_cases hv : v ≤ 1
  · cases he : elementsOk v stack
    · rcases of_not_elementsOk hv he with ⟨hv1, hl⟩ | ⟨e, hm, hl⟩
      · have := h1 hv1; omega
      · have := h2 e hm; omega
    · rfl
  · unfold elementsOk
    simp [hv]

/-- Under a version `v ≤ 1`, a stack with an element over 520 bytes fails
`elementsOk`. -/
theorem elementsOk_false_of_mem {v : Nat} {stack : List (List UInt8)} (hv : v ≤ 1)
    {e : List UInt8} (hm : e ∈ stack) (hl : 520 < e.length) : elementsOk v stack = false := by
  unfold elementsOk
  have : stack.any (fun e => decide (520 < e.length)) = true :=
    List.any_eq_true.mpr ⟨e, hm, by simpa using hl⟩
  simp [hv, this]

/-- **The link to the rule.** For a key-path verdict that is the rule's
`checkSchnorrSignature` with the witness's annex and no extension, every
outcome of `goWitnessOutcome` (with the rule's TAPROOT flag) is the rule's
`verifyWitnessProgram`: a rejection is a failure; a run of `script` on `st`
is `runWitnessScript` under witness v0 (no annex or tapleaf hash, weight `0`)
or under tapscript (the annex, a tapleaf hash with those bytes, the weight);
every other outcome is a success. -/
theorem verifyWitnessProgram_of_outcome (flags : Flags) (ctx : SpendContext)
    (wit stack : List (List UInt8)) (v : Nat) (p : List UInt8) (b16 : Bool)
    (keyOk : List UInt8 → Bool)
    (hkey : ∀ sig, keyOk sig =
      (match ctx.checkSchnorrSignature (Taproot.annex? wit) none sig p with
        | .ok () => true
        | .error _ => false)) :
    match goWitnessOutcome flags.taproot v p b16 wit stack keyOk with
    | .reject => ∃ e, verifyWitnessProgram flags ctx wit v p b16 = .error e
    | .run script st none =>
        verifyWitnessProgram flags ctx wit v p b16 =
          runWitnessScript flags .witnessV0 (ctx.signatureChecker none none) 0 script st
    | .run script st (some (annex, leaf, w)) =>
        ∃ h : Hash256, h.bytes = leaf ∧ verifyWitnessProgram flags ctx wit v p b16 =
          runWitnessScript flags .tapscript (ctx.signatureChecker annex (some h)) w script st
    | _ => verifyWitnessProgram flags ctx wit v p b16 = .ok () := by
  unfold goWitnessOutcome verifyWitnessProgram
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte]
    by_cases h20 : p.length = 20
    · simp only [h20, ↓reduceIte, show (20 : Nat) ≠ 32 by decide]
      by_cases h2 : wit.length = 2
      · simp only [h2, ↓reduceIte]
        rw [goPayToPubKeyHash_eq h20]
        by_cases ht : (Token.tokenize (payToWitnessKeyHashScript p)).isNone = true
        · simp only [ht, ↓reduceIte]
          exact executeWitnessScript_error_of_eval _ _ _ _ _ _ (by intro h; cases h)
            (eval_error_of_tokenize_none _ (Option.isNone_iff_eq_none.mp ht))
        · simp only [ht, Bool.false_eq_true, ↓reduceIte]
          cases he : elementsOk 0 wit.reverse
          · exact executeWitnessScript_error_of_elements _ _ _ _ _ _ (by intro h; cases h)
              (by rcases of_not_elementsOk (by omega) he with h | h
                  · exact absurd h.1 (by decide)
                  · exact Or.inr h)
          · exact executeWitnessScript_of_checks _ _ _ _ _ _ (by intro h; cases h)
              (of_elementsOk (by omega) he).2
      · simp only [h2, ↓reduceIte]
        exact ⟨_, rfl⟩
    · simp only [h20, ↓reduceIte]
      by_cases h32 : p.length = 32
      · simp only [h32, ↓reduceIte]
        rcases hl : wit.getLast? with _ | s
        · exact ⟨_, rfl⟩
        · simp only
          by_cases hsz : 10000 < s.length
          · simp only [hsz, ↓reduceIte]
            by_cases hh : Sha256.sha256 s = p
            · simp only [hh, ↓reduceIte]
              exact executeWitnessScript_error_of_eval _ _ _ _ _ _ (by intro h; cases h)
                ⟨_, Interpreter.eval_of_length_gt _ rfl hsz⟩
            · simp only [hh, ↓reduceIte]
              exact ⟨_, rfl⟩
          · simp only [hsz, ↓reduceIte]
            by_cases hh : Sha256.sha256 s = p
            · simp only [hh, ↓reduceIte, ne_eq, not_true_eq_false]
              by_cases ht : (Token.tokenize s).isNone = true
              · simp only [ht, ↓reduceIte]
                exact executeWitnessScript_error_of_eval _ _ _ _ _ _ (by intro h; cases h)
                  (eval_error_of_tokenize_none _ (Option.isNone_iff_eq_none.mp ht))
              · simp only [ht, Bool.false_eq_true, ↓reduceIte]
                cases he : elementsOk 0 wit.dropLast.reverse
                · exact executeWitnessScript_error_of_elements _ _ _ _ _ _
                    (by intro h; cases h)
                    (by rcases of_not_elementsOk (by omega) he with h | h
                        · exact absurd h.1 (by decide)
                        · exact Or.inr h)
                · exact executeWitnessScript_of_checks _ _ _ _ _ _ (by intro h; cases h)
                    (of_elementsOk (by omega) he).2
            · simp only [hh, ↓reduceIte, ne_eq, not_false_eq_true]
              exact ⟨_, rfl⟩
      · simp only [h32, ↓reduceIte]
        exact ⟨_, rfl⟩
  · simp only [hv, ↓reduceIte]
    by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · simp only [htc, and_self, ↓reduceIte]
      cases htf : flags.taproot
      · rfl
      · simp only [Bool.true_eq_false, ↓reduceIte]
        unfold verifyTaproot
        by_cases hw : wit = []
        · subst hw
          simp only [↓reduceIte]
          exact ⟨_, rfl⟩
        · simp only [hw, ↓reduceIte]
          rcases hs : (Taproot.stripAnnex wit).reverse with
            _ | ⟨control, _ | ⟨script, inputs⟩⟩
          · exact ⟨_, rfl⟩
          · simp only
            rw [hkey control]
            cases hc : ctx.checkSchnorrSignature (Taproot.annex? wit) none control p with
            | ok u => cases u; rfl
            | error e => exact ⟨e, rfl⟩
          · simp only
            rcases hpf : parseFieldsSpec control with _ | cb
            · simp only
              cases hp : Taproot.ControlBlock.parse control with
              | none => exact ⟨_, rfl⟩
              | some cb' =>
                simp only
                have hsp : Taproot.verifyScriptPath p control script = false := by
                  rw [Bool.eq_false_iff]
                  intro h
                  obtain ⟨lcb, hl, -⟩ := (goScriptPath_iff p control script).mp h
                  rw [hpf] at hl
                  cases hl
                rw [hsp]
                exact ⟨_, rfl⟩
            · simp only
              have hp : Taproot.ControlBlock.parse control = some cb := by
                unfold parseFieldsSpec at hpf
                split at hpf
                · split at hpf
                  · cases hpf; assumption
                  · cases hpf
                · cases hpf
              rw [hp]
              simp only
              by_cases htw : Taproot.tweakPubKey cb.internalKey (cb.merkleRoot script) =
                  some (cb.outputKeyOddY, p)
              · have hsp : Taproot.verifyScriptPath p control script = true :=
                  (goScriptPath_iff p control script).mpr ⟨cb, hpf, htw⟩
                simp only [htw, ne_eq, not_true_eq_false, ↓reduceIte, hsp, Bool.not_true,
                  Bool.false_eq_true]
                by_cases hfound : OpSuccessScan.scan script = .found
                · by_cases hlv : cb.leafVersion = tapscriptLeafVersion
                  · simp only [hlv, hfound, and_self, ↓reduceIte]
                    unfold executeWitnessScript
                    simp [hfound]
                  · simp only [hlv, false_and, ↓reduceIte, not_false_eq_true]
                · simp only [hfound, and_false, ↓reduceIte]
                  by_cases hlv : cb.leafVersion = tapscriptLeafVersion
                  · simp only [hlv, not_true_eq_false, ↓reduceIte]
                    by_cases ht : (Token.tokenize script).isNone = true
                    · simp only [ht, ↓reduceIte]
                      exact executeWitnessScript_error_of_eval _ _ _ _ _ _
                        (fun _ => hfound)
                        (eval_error_of_tokenize_none _ (Option.isNone_iff_eq_none.mp ht))
                    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
                      cases he : elementsOk 1 inputs
                      · exact executeWitnessScript_error_of_elements _ _ _ _ _ _
                          (fun _ => hfound) (by
                            rcases of_not_elementsOk (by omega) he with h | h
                            · exact Or.inl ⟨rfl, h.2⟩
                            · exact Or.inr h)
                      · refine ⟨tapleafHash tapscriptLeafVersion script, rfl, ?_⟩
                        obtain ⟨hl1, hl2⟩ := of_elementsOk (le_refl 1) he
                        exact executeWitnessScript_of_checks _ _ _ _ _ _
                          (fun _ => ⟨hfound, scan_ne_malformed_of_tokenize script
                            (Option.isSome_iff_ne_none.mpr (by simpa using ht)), hl1 rfl⟩) hl2
                  · simp only [hlv, not_false_eq_true, ↓reduceIte]
              · have hsp : Taproot.verifyScriptPath p control script = false := by
                  rw [Bool.eq_false_iff]
                  intro h
                  obtain ⟨lcb, hl, htw'⟩ := (goScriptPath_iff p control script).mp h
                  rw [hpf] at hl
                  cases hl
                  exact htw htw'
                simp only [htw, ne_eq, not_false_eq_true, ↓reduceIte, hsp]
                exact ⟨_, rfl⟩
    · simp only [htc, ↓reduceIte]
      rcases stack with _ | ⟨top, rest⟩
      · trivial
      · simp only
        split_ifs <;> trivial

set_option linter.unnecessarySeqFocus false in
/-- `rejectStack` happens only for a witness version other than 0, outside
the unwrapped 32-byte version 1 case, on a data stack that is empty, has a
false top, or, under version 1, has a bottom element over 520 bytes. -/
theorem rejectStack_cases {taproot : Bool} {v : Nat} {p : List UInt8} {b16 : Bool}
    {wit stack : List (List UInt8)} {keyOk : List UInt8 → Bool}
    (h : goWitnessOutcome taproot v p b16 wit stack keyOk = .rejectStack) :
    v ≠ 0 ∧ ¬ (v = 1 ∧ p.length = 32 ∧ b16 = false) ∧
      (stack = [] ∨ ∃ top rest, stack = top :: rest ∧
        (castToBool top = false ∨ (v = 1 ∧ 520 < (stack.getLast?.getD []).length))) := by
  unfold goWitnessOutcome at h
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte] at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h
  · by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · rw [ite_eq_right hv, ite_eq_left htc] at h
      split_ifs at h <;> (try split at h) <;> (try split at h) <;> (try split_ifs at h) <;>
        cases h
    · rw [ite_eq_right hv, ite_eq_right htc] at h
      refine ⟨hv, htc, ?_⟩
      rcases stack with _ | ⟨top, rest⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨top, rest, rfl, ?_⟩
        simp only at h
        by_cases ht : castToBool top = true
        · rw [ite_eq_left ht] at h
          by_cases hb : v = 1 ∧ 520 < ((top :: rest).getLast?.getD []).length
          · exact Or.inr hb
          · rw [ite_eq_right hb] at h; cases h
        · exact Or.inl (by simpa using ht)

end Perennial.TxscriptEngine.Setup
