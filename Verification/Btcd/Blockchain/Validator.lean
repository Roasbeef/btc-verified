import Blockchain.ValidateInput
import Perennial.Golang.Theory.Chan.Idioms.Bag
import Perennial.Golang.Theory.Chan.Idioms.Broadcast

/-!
  # The goroutine validator

  `checkBlockScripts` and `ValidateTransactionScripts` (`blockchain/scriptval.go`)
  hand their work items to `txValidator.Validate`, which checks them from
  several goroutines:

  ```go
  func (v *txValidator) Validate(items []*txValidateItem) error {
      if len(items) == 0 { return nil }
      maxGoRoutines := runtime.NumCPU() * 3
      ... // clamped to 1 .. len(items)
      for i := 0; i < maxGoRoutines; i++ { go v.validateHandler() }
      numInputs := len(items)
      currentItem := 0
      processedItems := 0
      for processedItems < numInputs {
          var validateChan chan *txValidateItem
          var item *txValidateItem
          if currentItem < numInputs {
              validateChan = v.validateChan
              item = items[currentItem]
          }
          select {
          case validateChan <- item:
              currentItem++
          case err := <-v.resultChan:
              processedItems++
              if err != nil { close(v.quitChan); return err }
          }
      }
      close(v.quitChan)
      return nil
  }
  ```

  Each handler receives an item from `validateChan` (or returns when
  `quitChan` is closed), runs `validateInput` on it, and sends the result on
  `resultChan` (or gives up when `quitChan` is closed); it returns after an
  error.

  `wpTxValidatorValidate` proves, in Perennial's concurrent separation logic,
  that `Validate(items)` returns `nil` exactly when every item's
  `validateInput` returns `nil`. The statement is generic in the items: for
  each item `k` a persistent resource `S` and the triple
  `{{ S }} validateInput(items[k], ...) {{ e; e = nil ↔ Q k }}` are given,
  and the result is `e = nil ↔ ∀ k < len(items), Q k`. `wpValidateItemsConcurrent`
  instantiates it with `wpValidateInput` for the items `txValidateItems`
  builds.

  The proof follows the item and result channels with Perennial's "bag"
  channel idiom and the quit channel with its "broadcast" idiom. Each item
  carries an exclusive ghost token for its index; the handler passes the
  token back with the result, together with the fact `e = nil ↔ Q k`. The
  main loop owns the tokens of the items not yet sent and of the results
  received, so the received indices are distinct and below the number of
  items sent; after `len(items)` results that are all `nil`, every index has
  been received.

  The proof is about partial correctness: when `Validate` returns, its result
  is the one stated. It does not show that `Validate` returns.

  Assumed: `NumCPUSpec`, that `runtime.NumCPU()` returns some `int`. Perennial
  at the pinned revision does not translate `runtime.NumCPU`; the snapshot
  names it (`BlockchainGoose/External.lean`) and no `FuncUnfold` instance is
  given, so every call goes through this hypothesis. The number of
  goroutines it yields does not enter the result.

  Checked claims:
  * `alloc_tokens`, `all_mem_of_nodup`: the ghost tokens, and the counting
    fact the main loop ends with.
  * `wpNewTxValidator`: `newTxValidator(vp, flags, sigCache, hashCache)`
    returns a validator with those fields and three fresh unbuffered
    channels.
  * `wpSendResult`, `wpValidateHandler`: the handler's result send and the
    handler.
  * `wpTxValidatorValidate`: the statement above.
  * `wpValidateItemsConcurrent`: `Validate` over the items of
    `txValidateItems(t, sh)` returns `nil` exactly when `scriptCheck`
    accepts every input of `itemIndices tx`, the result of the sequential
    `validateTxInputs` (`wpValidateTxInputs`).
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace BlockchainCheck
noncomputable section

/-- A list without duplicates, of length `n`, of numbers below `n`, holds
every number below `n`. -/
theorem all_mem_of_nodup {R : List Nat} {n : Nat} (hnd : R.Nodup) (hlen : R.length = n)
    (hsub : ∀ k ∈ R, k < n) : ∀ k < n, k ∈ R := by
  have hs : R.Subperm (List.range n) :=
    List.subperm_of_subset hnd (fun k hk => List.mem_range.2 (hsub k hk))
  have hp := hs.perm_of_length_le (by simp [hlen])
  intro k hk
  exact hp.mem_iff.2 (List.mem_range.2 hk)

section
variable {GF : BundledGFunctors} [AllG GF]

/-- The ghost token of index `k`. -/
abbrev tok (γ : GName) (k : Nat) : IProp GF := ghostMapElem γ k (DFrac.own 1) ()

theorem alloc_tokens_aux (γ : GName) (n : Nat) :
    ⊢ (ghostMapAuth γ 1 (∅ : GMap Nat Unit) : IProp GF) ==∗ ∃ m : GMap Nat Unit,
      ghostMapAuth γ 1 m ∗ ⌜∀ k, n ≤ k → m.lookup k = none⌝ ∗
      [∗list] k ∈ List.range n, tok γ k := by
  induction n with
  | zero =>
    iintro H
    imodintro
    iexists ∅
    iframe H
    isplitr
    · ipureintro; intro k _; rfl
    simp only [List.range_zero]
    iapply BigSepL.bigSepL_nil.2; iempintro
  | succ n ih =>
    iintro H
    imod ih $$ H with ⟨%m, H, %hm, Hs⟩
    imod ghost_map_insert (γ := γ) n () (hm n (Nat.le_refl n)) $$ H with ⟨H, Hn⟩
    imodintro
    iexists m.insert n ()
    iframe H
    isplitr
    · ipureintro
      intro k hk
      have hne : n ≠ k := by omega
      show (<[n := ()]> m) !! k = none
      rw [GMap.lookup_insert_ne m () hne]
      exact hm k (by omega)
    rw [List.range_succ]
    iapply BigSepL.bigSepL_append.2
    iframe Hs
    iapply BigSepL.bigSepL_singleton.2
    iexact Hn

/-- The first token of a run of consecutive indices. -/
theorem toks_split (γ : GName) (s r m : Nat) (h : r = m + 1) :
    ([∗list] k ∈ List.range' s r, (tok γ k : IProp GF)) ⊢
      tok γ s ∗ [∗list] k ∈ List.range' (s + 1) m, tok γ k := by
  subst h
  rw [List.range'_succ]
  exact BigSepL.bigSepL_cons.1

/-- A token is not among tokens held separately. -/
theorem tok_not_mem (γ : GName) (k : Nat) (L : List Nat) :
    ⊢ (tok γ k : IProp GF) -∗ ([∗list] j ∈ L, tok γ j) -∗
      ⌜k ∉ L⌝ ∗ tok γ k ∗ [∗list] j ∈ L, tok γ j := by
  induction L with
  | nil =>
    iintro Hk Hs
    iframe
    ipureintro; simp
  | cons j L ih =>
    iintro Hk Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Hj, Hs⟩
    by_cases hkj : k = j
    · subst hkj
      ihave %h := ghostMapElem_ne γ k k (DFrac.own 1) () () $$ Hk Hj
      exact absurd rfl h
    · icases ih $$ Hk Hs with ⟨%hn, Hk, Hs⟩
      iframe Hk
      isplitr
      · ipureintro
        simp [hkj, hn]
      iapply BigSepL.bigSepL_cons.2
      iframe

/-- Fresh exclusive tokens for the indices below `n`. -/
theorem alloc_tokens (n : Nat) :
    ⊢ |==> ∃ γ, ([∗list] k ∈ List.range n, (tok γ k : IProp GF)) := by
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%γ, H⟩
  imod alloc_tokens_aux γ n $$ H with ⟨%m, -, -, Hs⟩
  imodintro
  iexists γ
  iexact Hs

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics]

variable (GF) in
/-- **`runtime.NumCPU`** (module header): the call returns some `int`. -/
structure NumCPUSpec : Prop where
  /-- `runtime.NumCPU()` returns. -/
  spec : {{ (True : IProp GF) }}
      (App (Val #(functions runtime.NumCPU [])) (Val #()))
    {{ (n : w64), RET #n; True }}

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics]
variable [blockchain.txValidator.TypeAssumptions] [blockchain.txValidateItem.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions]

set_option goose.wp.extras true

/-- `v.sendResult(e)`: with the result channel a bag for `P` and `P e`,
the send hands `P e` to the channel, or the quit channel is closed. -/
theorem wpSendResult (v : Loc) (tv : blockchain.txValidator) (γr γq : ChanNames)
    (P : GoInterface → IProp GF) (e : GoInterface) :
    {{ v ↦□ tv ∗ isChanBag γr tv.resultChan' P ∗
        ownBroadcastChan tv.quitChan' γq iprop(True) .Unknown ∗ P e }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"sendResult"))
        (Val #e))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hv, #Hbag, #Hq, HP⟩
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance,
      tv.resultChan', γr, e
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    ihave #Hrch := is_bag_is_chan _ _ _ $$ Hbag
    iframe Hrch
    iapply bag_send_au $$ [$Hlc1 $Hlc2] Hbag HP
    inext
    wp_auto
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, tv.quitChan', γq
    isplitr
    · ipureintro; rfl
    ihave #Hqch := ownBroadcastChan_is_chan _ _ _ _ $$ Hq
    iframe Hqch
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hq
    iintro -
    wp_auto
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_nil.2
  itrivial


/-- `v.validateHandler()`: with the item channel a bag for `Pi`, the result
channel a bag for `Pr`, and `validateInput` taking an item meeting `Pi` to a
result meeting `Pr`, the handler, when it returns, returns `()`. -/
theorem wpValidateHandler (v : Loc) (tv : blockchain.txValidator) (γv γr γq : ChanNames)
    (Pi : Loc → IProp GF) (Pr : GoInterface → IProp GF) (S : IProp GF) [Persistent S]
    (hwork : ∀ p : Loc, {{ S ∗ Pi p }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
        (Val #tv.utxoView')) (Val #tv.flags')) (Val #tv.sigCache'))
      {{ (e : GoInterface), RET #e; Pr e }}) :
    {{ v ↦□ tv ∗ isChanBag γv tv.validateChan' Pi ∗ isChanBag γr tv.resultChan' Pr ∗
        ownBroadcastChan tv.quitChan' γq iprop(True) .Unknown ∗ S }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"validateHandler"))
        (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hv, #Hvb, #Hrb, #Hq, #HS⟩
  wp_auto_lc 2
  wp_for
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance,
      tv.validateChan', γv
    isplitr
    · ipureintro; rfl
    ihave #Hvch := is_bag_is_chan _ _ _ $$ Hvb
    iframe Hvch
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hvb
    inext
    iintro %p Hp
    wp_auto_lc 2
    wp_apply (hwork p) $$ [Hp] as %e He
    · iframe HS
      iexact Hp
    wp_apply (wpSendResult v tv γr γq Pr e) $$ [He]
    · iframe #
      iexact He
    cases e with
    | nil =>
      wp_auto
      wp_for_post
      iframe
    | ok i =>
      wp_auto
      wp_for_post
      iapply HΦ
      itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, tv.quitChan', γq
    isplitr
    · ipureintro; rfl
    ihave #Hqch := ownBroadcastChan_is_chan _ _ _ _ $$ Hq
    iframe Hqch
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hq
    iintro -
    wp_auto
    wp_for_post
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_nil.2
  itrivial


variable [FuncUnfold blockchain.newTxValidator [] blockchain.newTxValidator.impl] in
/-- `newTxValidator(vp, flags, sigCache, hashCache)` returns a validator with
those fields and three fresh unbuffered channels, each idle. -/
theorem wpNewTxValidator (vp : Loc) (flags : w32) (sigCache hashCache : Loc) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val #(functions blockchain.newTxValidator [])) (Val #vp))
        (Val #flags)) (Val #sigCache)) (Val #hashCache))
    {{ (v : Loc), RET #v; ∃ (tv : blockchain.txValidator) (γv γq γr : ChanNames),
        v ↦ tv ∗
        ⌜tv.utxoView' = vp ∧ tv.flags' = flags ∧ tv.sigCache' = sigCache ∧
          tv.hashCache' = hashCache⌝ ∗
        isChan tv.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tv.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tv.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle }} := by
  wp_start
  wp_auto
  wp_apply (chan.wp_make1 (V := Loc)) as %cv %γv ⟨#Hcv, -, Hov⟩
  wp_apply (chan.wp_make1 (V := Unit)) as %cq %γq ⟨#Hcq, -, Hoq⟩
  wp_apply (chan.wp_make1 (V := GoInterface)) as %cr %γr ⟨#Hcr, -, Hor⟩
  iapply HΦ
  iexists _, γv, γq, γr
  iframe
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl⟩
  iframe #


/-- The item channel's predicate: an item pointer comes with the token of its
index. -/
def itemPred (γ : GName) (its : List Loc) (p : Loc) : IProp GF :=
  iprop(∃ k : Nat, tok γ k ∗ ⌜its[k]? = some p⌝)

/-- The result channel's predicate: a result comes with the token of the
index of its item and the item's verdict. -/
def resultPred (γ : GName) (n : Nat) (Q : Nat → Prop) (e : GoInterface) : IProp GF :=
  iprop(∃ k : Nat, tok γ k ∗ ⌜k < n ∧ (e = interface.nil ↔ Q k)⌝)

/-- **The goroutine validator** (module header). For a validator `v` whose
three channels are fresh, items `its` and, for each item `k`, the triple
`{{ S }} validateInput(its[k], ...) {{ e; e = nil ↔ Q k }}`,
`v.Validate(items)` returns `nil` exactly when `Q k` holds of every item. -/
theorem wpTxValidatorValidate (NC : NumCPUSpec GF) (v : Loc) (tv : blockchain.txValidator)
    (items : GoSlice) (its : List Loc) (Q : Nat → Prop) (S : IProp GF) [Persistent S]
    (γv γq γr : ChanNames)
    (hval : ∀ (k : Nat) (p : Loc), its[k]? = some p → {{ S }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
        (Val #tv.utxoView')) (Val #tv.flags')) (Val #tv.sigCache'))
      {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ Q k⌝ }}) :
    {{ v ↦□ tv ∗ items ↦*□ its ∗ S ∗
        isChan tv.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tv.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tv.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"Validate"))
        (Val #items))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ k < its.length, Q k⌝ }} := by
  wp_start as ⟨#Hv, #Hits, #HS, #Hcv, Hov, #Hcq, Hoq, #Hcr, Hor⟩
  ihave %Hlen := ownSlice_len $$ Hits
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    simp only [true_iff]
    intro k hk
    have e1 : sint.nat items.len = (sint.Z items.len).toNat := rfl
    have : sint.Z items.len = 0 := by rw [Hif]; rfl
    omega
  have hn0 : 0 < its.length := by
    have e1 : sint.nat items.len = (sint.Z items.len).toNat := rfl
    have : sint.Z items.len ≠ 0 := fun h => Hif (by word)
    omega
  -- ghost state: one token per item, the two bag channels and the quit broadcast
  imod alloc_tokens (GF := GF) its.length with ⟨%γ, Htoks⟩
  imod start_bag (itemPred γ its) _ tv.validateChan' γv trivial $$ Hcv Hov with #Hvb
  imod start_bag (resultPred γ its.length Q) _ tv.resultChan' γr trivial $$ Hcr Hor with #Hrb
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γq tv.quitChan' $$ Hcq Hoq with Hqown
  ihave #Hq := ownBroadcastChan_Unknown _ _ _ _ $$ Hqown
  have hwork : ∀ p : Loc, {{ S ∗ itemPred γ its p }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
        (Val #tv.utxoView')) (Val #tv.flags')) (Val #tv.sigCache'))
      {{ (e : GoInterface), RET #e; resultPred γ its.length Q e }} := by
    intro p
    iintro %Φ' ⟨#HS', Hp⟩ HΦ'
    unfold itemPred
    icases Hp with ⟨%k, Hk, %hk⟩
    iapply (hval k p hk) $$ [] [HΦ' Hk]
    · iexact HS'
    inext
    iintro %e %he
    iapply HΦ'
    unfold resultPred
    iexists k
    iframe Hk
    ipureintro
    exact ⟨(List.getElem?_eq_some_iff.1 hk).1, he⟩
  wp_apply NC.spec as %ncpu -
  wp_join (iprop(∃ mg : w64, maxGoRoutines_ptr ↦ mg ∗ items_ptr ↦ items))
    with [maxGoRoutines items]
  all_goals first | (iexists _; iframe; done) |
    (wp_auto; (try wp_join_done); iexists _; iframe; done) | skip
  iintro ⟨%mg1, maxGoRoutines, items⟩
  wp_auto
  wp_join (iprop(∃ mg : w64, maxGoRoutines_ptr ↦ mg ∗ items_ptr ↦ items))
    with [maxGoRoutines items]
  all_goals first | (iexists _; iframe; done) |
    (wp_auto; (try wp_join_done); iexists _; iframe; done) | skip
  iintro ⟨%mg2, maxGoRoutines, items⟩
  wp_auto
  -- start the handlers
  ihave HI : iprop(∃ n : w64, "i" ∷ i_ptr ↦ n) $$ [i]
  · iexists _; iframe
  wp_for HI
  by_cases hgo : sint.Z n < sint.Z mg2
  · rw [decide_eq_true hgo]
    simp only [ite_true]
    wp_auto
    wp_apply wp_fork $$ []
    · wp_apply (wpValidateHandler v tv γv γr γq (itemPred γ its) (resultPred γ its.length Q) S
        hwork) $$ []
      · iframe #
      ipureintro; simp
    wp_for_post
    iframe
    iexists _
    iframe
  rw [decide_eq_false hgo]
  simp only [Bool.false_eq_true, ite_false]
  wp_auto_lc 2
  -- the main loop
  have e1 : sint.nat items.len = (sint.Z items.len).toNat := rfl
  ihave HI2 : iprop(∃ (c pr : w64) (R : List Nat),
      "currentItem" ∷ currentItem_ptr ↦ c ∗ "processedItems" ∷ processedItems_ptr ↦ pr ∗
      "Hqown" ∷ ownBroadcastChan tv.quitChan' γq iprop(True) .Pending ∗
      "HR" ∷ ([∗list] k ∈ R, tok γ k) ∗
      "HU" ∷ ([∗list] k ∈ List.range' (sint.Z c).toNat (its.length - (sint.Z c).toNat),
        tok γ k) ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z c ∧ sint.Z c ≤ sint.Z items.len ∧ 0 ≤ sint.Z pr ∧ R.Nodup ∧
        R.length = (sint.Z pr).toNat ∧ ∀ k ∈ R, k < (sint.Z c).toNat ∧ Q k⌝)
      $$ [currentItem processedItems Hqown Htoks]
  · have h0 : sint.Z (W64 0) = 0 := rfl
    iexists (W64 0), (W64 0), []
    rw [h0, Int.toNat_zero, Nat.sub_zero, ← List.range_eq_range']
    iframe
    simp only [named]
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro
    refine ⟨le_refl _, by omega, le_refl _, List.nodup_nil, rfl, by simp⟩
  wp_for HI2
  obtain ⟨hc0, hcn, hpr0, hnd, hRlen, hR⟩ := Hinv
  by_cases hlive : sint.Z pr < sint.Z items.len
  · rw [decide_eq_true hlive]
    cleanup_bool_decide
    wp_auto
    wp_join (iprop(∃ (ch : GoChan) (it : Loc), validateChan_ptr ↦ ch ∗ item_ptr ↦ it ∗
        items_ptr ↦ items ∗ currentItem_ptr ↦ c ∗ numInputs_ptr ↦ items.len ∗ v_ptr ↦ v ∗
        ⌜(sint.Z c < sint.Z items.len ∧ ch = tv.validateChan' ∧
            its[(sint.Z c).toNat]? = some it) ∨
          (¬ sint.Z c < sint.Z items.len ∧ ch = chan.nil)⌝))
      with [validateChan item items currentItem numInputs v]
    · obtain ⟨p, hp⟩ : ∃ p, its[(sint.Z c).toNat]? = some p :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      try wp_auto
      rw [ite_eq_left ⟨hc0, Hif⟩]
      wp_apply wp_load_slice_index items (sint.Z c) its DFrac.discard p hc0 $$ [] as -
      · iframe Hits; ipureintro; exact hp
      try wp_join_done
      iexists _, _
      iframe
      ipureintro
      exact Or.inl ⟨Hif, rfl, hp⟩
    · try wp_join_done
      iexists _, _
      iframe
      ipureintro
      exact Or.inr ⟨Hif, rfl⟩
    iintro ⟨%ch, %it, validateChan, item, items, currentItem, numInputs, v, %Hch⟩
    wp_auto
    wp_apply_core chan.wp_select_blocking_nil
    iapply BigAndL.bigAndL_cons.2
    isplit
    · rcases Hch with ⟨hc, rfl, hit⟩ | ⟨hc, rfl⟩
      · ileft
        dsimp only [chan.blockingClausePre]
        iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance,
          tv.validateChan', γv, it
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        ihave #Hvch := is_bag_is_chan _ _ _ $$ Hvb
        iframe Hvch
        icases toks_split γ (sint.Z c).toNat (its.length - (sint.Z c).toNat)
          (its.length - (sint.Z c).toNat - 1) (by omega) $$ HU with ⟨Hc, HU⟩
        iapply bag_send_au $$ [$Hlc1 $Hlc2] Hvb [Hc]
        · unfold itemPred
          iexists _
          iframe Hc
          ipureintro; exact hit
        inext
        wp_auto_lc 2
        wp_for_post
        iframe
        iexists (c + W64 1), pr, R
        iframe
        have hc1 : (sint.Z (c + W64 1)).toNat = (sint.Z c).toNat + 1 := by
          have : sint.Z (c + W64 1) = sint.Z c + 1 := by word
          omega
        rw [hc1, show its.length - ((sint.Z c).toNat + 1) = its.length - (sint.Z c).toNat - 1
          by omega]
        iframe
        ipureintro
        have : sint.Z (c + W64 1) = sint.Z c + 1 := by word
        refine ⟨by omega, by omega, hpr0, hnd, hRlen, fun k hk => ?_⟩
        obtain ⟨h1, h2⟩ := hR k hk
        exact ⟨by omega, h2⟩
      · iright
        iapply (chan.nilClausePre_send (V := Loc) _ it _ rfl)
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      dsimp only [chan.blockingClausePre]
      iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance,
        tv.resultChan', γr
      isplitr
      · ipureintro; rfl
      ihave #Hrch := is_bag_is_chan _ _ _ $$ Hrb
      iframe Hrch
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hrb
      inext
      iintro %e He
      wp_auto_lc 2
      unfold resultPred
      icases He with ⟨%k, Hk, %hk⟩
      icases tok_not_mem γ k R $$ Hk HR with ⟨%hkR, Hk, HR⟩
      icases tok_not_mem γ k _ $$ Hk HU with ⟨%hkU, Hk, HU⟩
      have hkc : k < (sint.Z c).toNat := by
        rw [List.mem_range'_1] at hkU
        omega
      have hpr1 : sint.Z (pr + W64 1) = sint.Z pr + 1 := by word
      cases e with
      | nil =>
        wp_auto
        wp_for_post
        iframe
        iexists c, (pr + W64 1), (k :: R)
        iframe
        try (isplitl [Hk HR]; · (iapply BigSepL.bigSepL_cons.2; iframe))
        ipureintro
        refine ⟨hc0, hcn, by omega, List.nodup_cons.2 ⟨hkR, hnd⟩, ?_, ?_⟩
        · rw [List.length_cons, hRlen, hpr1]; omega
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hkc, hk.2.mp rfl⟩
          · exact hR j hj
      | ok ie =>
        wp_auto
        wp_apply (wp_broadcast_chan_close (ty := go.GoType.ChannelType go.ChanDir.sendrecv
          (go.GoType.StructType [])) tv.quitChan' γq iprop(True)) $$ [$Hqown] as -
        · iintro !>; itrivial
        wp_for_post
        iapply HΦ
        ipureintro
        constructor
        · intro h; cases h
        · intro hall
          exact absurd (hk.2.mpr (hall k hk.1)) (by simp)
    iapply BigAndL.bigAndL_nil.2
    itrivial
  -- every item processed
  rw [decide_eq_false hlive]
  cleanup_bool_decide
  repeat rw [ite_eq_right (by decide)]
  wp_auto
  wp_apply (wp_broadcast_chan_close (ty := go.GoType.ChannelType go.ChanDir.sendrecv
    (go.GoType.StructType [])) tv.quitChan' γq iprop(True)) $$ [$Hqown] as -
  · iintro !>; itrivial
  iapply HΦ
  ipureintro
  simp only [true_iff]
  have hsub : ∀ k ∈ R, k < its.length := fun k hk => by
    have := (hR k hk).1
    omega
  have hle : R.length ≤ its.length := by
    have := (List.subperm_of_subset hnd (fun j hj => List.mem_range.2 (hsub j hj))).length_le
    simpa using this
  have hlen' : R.length = its.length := by omega
  intro k hk
  exact (hR k (all_mem_of_nodup hnd hlen' hsub k hk)).2

end

end
end BlockchainCheck
end Perennial
