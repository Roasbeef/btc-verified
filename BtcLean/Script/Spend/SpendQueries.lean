import BtcLean.Script.Spend.Queries
import BtcLean.Script.Spend.SpendQuery
import BtcLean.Script.Spend.VerifyScriptBy

/-!
  # The queries a whole spend asks of its transaction

  `eval_congr_queries` says a script run depends on its checker only through
  the queries it asks. This module carries that to the whole spend rule,
  over the spend-checker forms of `Spend.VerifyScriptBy`, and through their
  `rfl` equations to `verifyScript` and `scriptCheck` themselves.

  `verifyScriptQueries` lists the `SpendQuery` values a spend asks, in
  order, following `verifyScriptBy`'s control flow and stopping where it
  fails:

  * the queries of the scriptSig and scriptPubKey runs (`verifyLegacyQueries`
    under the checker with no annex or tapleaf hash, lifted);
  * for a native witness program with an empty scriptSig, those of
    `verifyWitnessProgramQueries`; then, if that passed,
  * for a P2SH scriptPubKey, those of `verifyPayToScriptHashQueries`: the
    redeem script's run, then, for a P2SH-wrapped witness program, the
    program's.

  `verifyWitnessProgramQueries` covers every witness-program kind the rule
  runs a script or a signature check for: P2WSH and P2WPKH (one witness
  script run), the Taproot key path (one Schnorr query with no extension)
  and a tapscript leaf (its run, lifted with the leaf's extension). The
  other kinds (wrong lengths, upgradable versions, a P2SH-wrapped version 1
  program, Taproot with the flag off, a non-tapscript leaf version, a failed
  control block or commitment) ask nothing.

  As for `evalQueries`, `Spend.SpendStrategy` proves that each list holds
  exactly the queries the rule asks: it restates each step as a `Strategy`
  over `SpendQuery`, with no access to the spend checker except asking, and
  proves that under any spend checker's answers it runs to the `…By` form
  and asks exactly the `…Queries` list (`run_scriptCheckStrategy`,
  `path_scriptCheckStrategy`, and the same pair for each step). The strategy
  is the rule's own control flow restated and proved equal to it, so this
  is not a minimality claim, and minimality is false: a spend whose script
  runs `OP_CHECKSIG OP_DROP` asks a signature query whose answer does not
  change the verdict. The theorems in this module show the list is enough.

  Checked claims:
  * `verifyTaprootBy_congr_queries`, `verifyWitnessProgramBy_congr_queries`,
    `verifyPayToScriptHashBy_congr_queries`, `verifyScriptBy_congr_queries`,
    `scriptCheckBy_congr_queries`: each step gives the same result under two
    spend checkers that answer alike every query it asks the first.
  * `verifyTaprootQueries_congr`, `verifyWitnessProgramQueries_congr`,
    `verifyPayToScriptHashQueries_congr`, `verifyScriptQueries_congr`,
    `scriptCheckQueries_congr`: two such spend checkers are asked the same
    queries.
  * `verifyScript_congr_queries`, `scriptCheck_congr_queries`: the spend
    verdict and the script judgment under the transaction's own answers
    equal those under any spend checker that agrees with them on the queries
    the spend asks the transaction.
-/

namespace BtcLean.Script

open SpendChecker

/-! ## The query lists -/

/-- The queries of a Taproot spend with the TAPROOT flag on: on the key path,
the one Schnorr query with the annex, no extension and the program as key; on
a tapscript leaf whose control block parses and commits, the queries of the
leaf's run under the checker for the annex and tapleaf hash; none otherwise. -/
def verifyTaprootQueries (flags : Flags) (sc : SpendChecker) (witness : List (List UInt8))
    (program : List UInt8) : List SpendQuery :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => []
  | [sig] => [.schnorr annex none sig program]
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | none => []
    | some cb =>
      if !Taproot.verifyScriptPath program control script then []
      else if cb.leafVersion = tapscriptLeafVersion then
        SpendQuery.lift annex (some (tapleafHash cb.leafVersion script))
          (executeWitnessScriptQueries flags .tapscript
            (sc.signatureChecker annex (some (tapleafHash cb.leafVersion script)))
            (witnessSerializedSize witness + 50) script inputs)
      else []

/-- The queries of `VerifyWitnessProgram`: those of the P2WSH or P2WPKH
script run under the checker with no annex or tapleaf hash, those of a
Taproot spend with the flag on, and none for every other kind. -/
def verifyWitnessProgramQueries (flags : Flags) (sc : SpendChecker)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    List SpendQuery :=
  if version = 0 then
    if program.length = 32 then
      match witness.getLast? with
      | none => []
      | some script =>
        if Sha256.sha256 script = program then
          SpendQuery.lift none none
            (executeWitnessScriptQueries flags .witnessV0 (sc.signatureChecker none none) 0 script
              witness.dropLast.reverse)
        else []
    else if program.length = 20 then
      if witness.length = 2 then
        SpendQuery.lift none none
          (executeWitnessScriptQueries flags .witnessV0 (sc.signatureChecker none none) 0
            (payToWitnessKeyHashScript program) witness.reverse)
      else []
    else []
  else if version = 1 ∧ program.length = 32 ∧ isP2sh = false then
    if flags.taproot then verifyTaprootQueries flags sc witness program else []
  else []

/-- The queries of the P2SH step: for a push-only scriptSig and a non-empty
stack, those of the redeem script's run, then, if it left a true top and is a
witness program under WITNESS pushed canonically, those of that program. -/
def verifyPayToScriptHashQueries (flags : Flags) (sc : SpendChecker) (scriptSig : List UInt8)
    (witness : List (List UInt8)) (stack : List (List UInt8)) : List SpendQuery :=
  if !isPushOnly scriptSig then [] else
  match stack with
  | [] => []
  | redeemScript :: rest =>
    SpendQuery.lift none none
        (evalQueries flags .base (sc.signatureChecker none none) 0 redeemScript rest) ++
      match eval flags .base (sc.signatureChecker none none) 0 redeemScript rest with
      | .error _ => []
      | .ok [] => []
      | .ok (top :: _) =>
        if !castToBool top then [] else
        match flags.witness, witnessProgram? redeemScript with
        | true, some (version, program) =>
          if scriptSig ≠ pushEncoding redeemScript then []
          else verifyWitnessProgramQueries flags sc witness version program true
        | _, _ => []

/-- The queries of `VerifyScript` for one input: those of the legacy rule,
then, if it passed, those of a native witness program, then, if that passed,
those of the P2SH step. -/
def verifyScriptQueries (flags : Flags) (sc : SpendChecker) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : List SpendQuery :=
  SpendQuery.lift none none
      (verifyLegacyQueries flags (sc.signatureChecker none none) scriptSig scriptPubKey) ++
    match verifyLegacyStacks flags (sc.signatureChecker none none) scriptSig scriptPubKey with
    | .error _ => []
    | .ok stack =>
      match flags.witness, witnessProgram? scriptPubKey with
      | true, some (version, program) =>
        if scriptSig ≠ [] then [] else
        verifyWitnessProgramQueries flags sc witness version program false ++
          match verifyWitnessProgramBy flags sc witness version program false with
          | .error _ => []
          | .ok () =>
            if flags.p2sh && isPayToScriptHash scriptPubKey then
              verifyPayToScriptHashQueries flags sc scriptSig witness stack
            else []
      | _, _ =>
        if flags.p2sh && isPayToScriptHash scriptPubKey then
          verifyPayToScriptHashQueries flags sc scriptSig witness stack
        else []

/-- The queries of the script judgment of input `i` spending a coin list:
those of `verifyScriptQueries` on the input's scriptSig and witness and the
coin's scriptPubKey, when the coins match the inputs and the index names
both; none otherwise. -/
def scriptCheckQueries (flags : Flags) (sc : SpendChecker) (coins : List Coin) (i : Nat)
    (tx : Tx) : List SpendQuery :=
  if coins.length ≠ tx.body.inputs.val.length then [] else
  match tx.body.inputs.val[i]?, coins[i]? with
  | some input, some coin =>
    verifyScriptQueries flags sc input.scriptSig.code.val coin.output.scriptPubKey.code.val
      (tx.inputWitness i)
  | _, _ => []

/-! ## Congruence -/

/-- Lifting equal query lists gives equal lists. -/
private theorem lift_congr {annex : Option (List UInt8)} {leaf : Option Hash256}
    {qs₁ qs₂ : List Query} (h : qs₁ = qs₂) :
    SpendQuery.lift annex leaf qs₁ = SpendQuery.lift annex leaf qs₂ := by
  rw [h]

/-- A Taproot spend gives the same result under two spend checkers that
answer alike every query it asks the first. -/
theorem verifyTaprootBy_congr_queries {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {witness : List (List UInt8)} {program : List UInt8}
    (h : sc₁.AgreeOn sc₂ (verifyTaprootQueries flags sc₁ witness program)) :
    verifyTaprootBy flags sc₁ witness program = verifyTaprootBy flags sc₂ witness program := by
  unfold verifyTaprootQueries at h
  unfold verifyTaprootBy
  simp only at h ⊢
  rcases hw : (Taproot.stripAnnex witness).reverse with _ | ⟨control, _ | ⟨script, inputs⟩⟩ <;>
    simp only [hw] at h ⊢
  · exact answer_schnorr (h _ (List.mem_singleton_self _))
  · rcases hp : Taproot.ControlBlock.parse control with _ | cb <;> simp only [hp] at h ⊢
    split_ifs at h ⊢
    · rfl
    · exact executeWitnessScript_congr_queries (agreeOn_lift h)
    · rfl

/-- Two spend checkers that answer alike every query a Taproot spend asks the
first are asked the same queries. -/
theorem verifyTaprootQueries_congr {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {witness : List (List UInt8)} {program : List UInt8}
    (h : sc₁.AgreeOn sc₂ (verifyTaprootQueries flags sc₁ witness program)) :
    verifyTaprootQueries flags sc₁ witness program =
      verifyTaprootQueries flags sc₂ witness program := by
  unfold verifyTaprootQueries at h ⊢
  simp only at h ⊢
  rcases hw : (Taproot.stripAnnex witness).reverse with _ | ⟨control, _ | ⟨script, inputs⟩⟩ <;>
    simp only [hw] at h ⊢
  · rcases hp : Taproot.ControlBlock.parse control with _ | cb <;> simp only [hp] at h ⊢
    split_ifs at h ⊢
    · rfl
    · exact lift_congr (executeWitnessScriptQueries_congr (agreeOn_lift h))
    · rfl

/-- `VerifyWitnessProgram` gives the same result under two spend checkers
that answer alike every query it asks the first. -/
theorem verifyWitnessProgramBy_congr_queries {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {witness : List (List UInt8)} {version : Nat} {program : List UInt8} {isP2sh : Bool}
    (h : sc₁.AgreeOn sc₂ (verifyWitnessProgramQueries flags sc₁ witness version program isP2sh)) :
    verifyWitnessProgramBy flags sc₁ witness version program isP2sh =
      verifyWitnessProgramBy flags sc₂ witness version program isP2sh := by
  unfold verifyWitnessProgramQueries at h
  unfold verifyWitnessProgramBy
  split_ifs at h ⊢
  all_goals first
    | rfl
    | exact executeWitnessScript_congr_queries (agreeOn_lift h)
    | exact verifyTaprootBy_congr_queries h
    | skip
  all_goals
    rcases hl : witness.getLast? with _ | script <;> simp only [hl] at h ⊢
    split_ifs at h ⊢
    · exact executeWitnessScript_congr_queries (agreeOn_lift h)
    · rfl

/-- Two spend checkers that answer alike every query `VerifyWitnessProgram`
asks the first are asked the same queries. -/
theorem verifyWitnessProgramQueries_congr {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {witness : List (List UInt8)} {version : Nat} {program : List UInt8} {isP2sh : Bool}
    (h : sc₁.AgreeOn sc₂ (verifyWitnessProgramQueries flags sc₁ witness version program isP2sh)) :
    verifyWitnessProgramQueries flags sc₁ witness version program isP2sh =
      verifyWitnessProgramQueries flags sc₂ witness version program isP2sh := by
  unfold verifyWitnessProgramQueries at h ⊢
  split_ifs at h ⊢
  all_goals first
    | rfl
    | exact lift_congr (executeWitnessScriptQueries_congr (agreeOn_lift h))
    | exact verifyTaprootQueries_congr h
    | skip
  all_goals
    rcases hl : witness.getLast? with _ | script <;> simp only [hl] at h ⊢
    split_ifs at h ⊢
    · exact lift_congr (executeWitnessScriptQueries_congr (agreeOn_lift h))
    · rfl

/-- The P2SH step gives the same result under two spend checkers that answer
alike every query it asks the first. -/
theorem verifyPayToScriptHashBy_congr_queries {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {scriptSig : List UInt8} {witness stack : List (List UInt8)}
    (h : sc₁.AgreeOn sc₂ (verifyPayToScriptHashQueries flags sc₁ scriptSig witness stack)) :
    verifyPayToScriptHashBy flags sc₁ scriptSig witness stack =
      verifyPayToScriptHashBy flags sc₂ scriptSig witness stack := by
  unfold verifyPayToScriptHashQueries at h
  unfold verifyPayToScriptHashBy
  split_ifs at h ⊢
  · rfl
  · cases stack with
    | nil => rfl
    | cons redeemScript rest =>
      simp only at h ⊢
      rw [AgreeOn.append] at h
      rw [← eval_congr_queries (agreeOn_lift h.1)]
      have h₂ := h.2
      cases he : eval flags .base (sc₁.signatureChecker none none) 0 redeemScript rest with
      | error e => rfl
      | ok result =>
        rw [he] at h₂
        cases result with
        | nil => rfl
        | cons top _ =>
          rcases hw : flags.witness with _ | _ <;>
            rcases hp : witnessProgram? redeemScript with _ | ⟨version, program⟩ <;>
            (simp only [hw, hp] at h₂ ⊢
             all_goals split_ifs at h₂ ⊢ <;>
               first | rfl | rw [verifyWitnessProgramBy_congr_queries h₂])

/-- Two spend checkers that answer alike every query the P2SH step asks the
first are asked the same queries. -/
theorem verifyPayToScriptHashQueries_congr {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {scriptSig : List UInt8} {witness stack : List (List UInt8)}
    (h : sc₁.AgreeOn sc₂ (verifyPayToScriptHashQueries flags sc₁ scriptSig witness stack)) :
    verifyPayToScriptHashQueries flags sc₁ scriptSig witness stack =
      verifyPayToScriptHashQueries flags sc₂ scriptSig witness stack := by
  unfold verifyPayToScriptHashQueries at h ⊢
  split_ifs at h ⊢
  · rfl
  · cases stack with
    | nil => rfl
    | cons redeemScript rest =>
      simp only at h ⊢
      rw [AgreeOn.append] at h
      have h₁ := agreeOn_lift h.1
      rw [← eval_congr_queries h₁, lift_congr (evalQueries_congr h₁)]
      have h₂ := h.2
      congr 1
      cases he : eval flags .base (sc₁.signatureChecker none none) 0 redeemScript rest with
      | error e => rfl
      | ok result =>
        rw [he] at h₂
        cases result with
        | nil => rfl
        | cons top _ =>
          rcases hw : flags.witness with _ | _ <;>
            rcases hp : witnessProgram? redeemScript with _ | ⟨version, program⟩ <;>
            (simp only [hw, hp] at h₂ ⊢
             all_goals split_ifs at h₂ ⊢ <;>
               first | rfl | exact verifyWitnessProgramQueries_congr h₂)

/-- `VerifyScript` gives the same verdict under two spend checkers that
answer alike every query it asks the first. -/
theorem verifyScriptBy_congr_queries {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : sc₁.AgreeOn sc₂ (verifyScriptQueries flags sc₁ scriptSig scriptPubKey witness)) :
    verifyScriptBy flags sc₁ scriptSig scriptPubKey witness =
      verifyScriptBy flags sc₂ scriptSig scriptPubKey witness := by
  unfold verifyScriptQueries at h
  rw [AgreeOn.append] at h
  obtain ⟨hl, hr⟩ := h
  unfold verifyScriptBy
  rw [← verifyLegacyStacks_congr_queries (agreeOn_lift hl)]
  cases hs : verifyLegacyStacks flags (sc₁.signatureChecker none none) scriptSig scriptPubKey with
  | error e => rfl
  | ok stack =>
    rw [hs] at hr
    simp only [bind, Except.bind]
    rcases hw : flags.witness with _ | _ <;>
      rcases hp : witnessProgram? scriptPubKey with _ | ⟨version, program⟩ <;>
      simp only [hw, hp] at hr ⊢
    case ok.true.some =>
      split_ifs at hr ⊢
      · rfl
      all_goals
        rw [AgreeOn.append] at hr
        rw [← verifyWitnessProgramBy_congr_queries hr.1]
        all_goals
          have hr₂ := hr.2
          cases hv : verifyWitnessProgramBy flags sc₁ witness version program false with
          | error e => rfl
          | ok u =>
            rw [hv] at hr₂
            simp only [Except.map] at hr₂ ⊢
            all_goals first | rfl | rw [verifyPayToScriptHashBy_congr_queries hr₂]
    all_goals
      split_ifs at hr ⊢ <;> first | rfl | rw [verifyPayToScriptHashBy_congr_queries hr]

/-- Two spend checkers that answer alike every query `VerifyScript` asks the
first are asked the same queries. -/
theorem verifyScriptQueries_congr {flags : Flags} {sc₁ sc₂ : SpendChecker}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : sc₁.AgreeOn sc₂ (verifyScriptQueries flags sc₁ scriptSig scriptPubKey witness)) :
    verifyScriptQueries flags sc₁ scriptSig scriptPubKey witness =
      verifyScriptQueries flags sc₂ scriptSig scriptPubKey witness := by
  unfold verifyScriptQueries at h ⊢
  rw [AgreeOn.append] at h
  obtain ⟨hl, hr⟩ := h
  have hl' := agreeOn_lift hl
  rw [lift_congr (verifyLegacyQueries_congr hl'), ← verifyLegacyStacks_congr_queries hl']
  congr 1
  cases hs : verifyLegacyStacks flags (sc₁.signatureChecker none none) scriptSig scriptPubKey with
  | error e => rfl
  | ok stack =>
    rw [hs] at hr
    rcases hw : flags.witness with _ | _ <;>
      rcases hp : witnessProgram? scriptPubKey with _ | ⟨version, program⟩ <;>
      simp only [hw, hp] at hr ⊢
    case true.some =>
      split_ifs at hr ⊢
      · rfl
      all_goals
        rw [AgreeOn.append] at hr
        rw [verifyWitnessProgramQueries_congr hr.1, ← verifyWitnessProgramBy_congr_queries hr.1]
        all_goals
          congr 1
          have hr₂ := hr.2
          cases hv : verifyWitnessProgramBy flags sc₁ witness version program false with
          | error e => rfl
          | ok u =>
            rw [hv] at hr₂
            simp only at hr₂ ⊢
            exact verifyPayToScriptHashQueries_congr hr₂
    all_goals
      split_ifs at hr ⊢ <;> first | rfl | exact verifyPayToScriptHashQueries_congr hr

/-- The script judgment of input `i` spending a coin list gives the same
verdict under two spend checkers that answer alike every query it asks the
first. -/
theorem scriptCheckBy_congr_queries {flags : Flags} {sc₁ sc₂ : SpendChecker} {coins : List Coin}
    {i : Nat} {tx : Tx} (h : sc₁.AgreeOn sc₂ (scriptCheckQueries flags sc₁ coins i tx)) :
    scriptCheckBy flags sc₁ coins i tx = scriptCheckBy flags sc₂ coins i tx := by
  unfold scriptCheckQueries at h
  unfold scriptCheckBy
  split_ifs at h ⊢
  · rfl
  · rcases hi : tx.body.inputs.val[i]? with _ | input <;>
      rcases hc : coins[i]? with _ | coin <;>
      simp only [hi, hc] at h ⊢
    rw [verifyScriptBy_congr_queries h]

/-- Two spend checkers that answer alike every query the script judgment of
input `i` spending a coin list asks the first are asked the same queries. -/
theorem scriptCheckQueries_congr {flags : Flags} {sc₁ sc₂ : SpendChecker} {coins : List Coin}
    {i : Nat} {tx : Tx} (h : sc₁.AgreeOn sc₂ (scriptCheckQueries flags sc₁ coins i tx)) :
    scriptCheckQueries flags sc₁ coins i tx = scriptCheckQueries flags sc₂ coins i tx := by
  unfold scriptCheckQueries at h ⊢
  split_ifs at h ⊢
  · rfl
  · rcases hi : tx.body.inputs.val[i]? with _ | input <;>
      rcases hc : coins[i]? with _ | coin <;>
      simp only [hi, hc] at h ⊢
    exact verifyScriptQueries_congr h

/-- The spend verdict under a context equals the verdict under any spend
checker that answers alike every query the spend asks the context's own
checks. -/
theorem verifyScript_congr_queries {flags : Flags} {ctx : SpendContext} {sc : SpendChecker}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : ctx.spendChecker.AgreeOn sc
      (verifyScriptQueries flags ctx.spendChecker scriptSig scriptPubKey witness)) :
    verifyScript flags ctx scriptSig scriptPubKey witness =
      verifyScriptBy flags sc scriptSig scriptPubKey witness := by
  rw [verifyScript_eq_verifyScriptBy]
  exact verifyScriptBy_congr_queries h

/-- The script judgment of input `i` spending a coin list equals its
spend-checker form under any spend checker that answers alike every query it
asks the checks of the context those coins, that index and that transaction
make. -/
theorem scriptCheck_congr_queries {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
    {sc : SpendChecker}
    (h : (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩).AgreeOn sc
      (scriptCheckQueries flags (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩)
        coins i tx)) :
    scriptCheck flags coins i tx = scriptCheckBy flags sc coins i tx := by
  rw [scriptCheck_eq_scriptCheckBy]
  exact scriptCheckBy_congr_queries h

end BtcLean.Script
