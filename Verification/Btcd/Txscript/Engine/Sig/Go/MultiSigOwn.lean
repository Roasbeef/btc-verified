import Txscript.Engine.Sig.Go.MultiSigStruct
import Txscript.Engine.Sig.ParsedSigInfo
import Txscript.Crypto.Contracts

/-!
  # Ownership of `opcodeCheckMultiSig`'s key and signature slices

  `opcodeCheckMultiSig` pops the keys into a `[][]byte` and the signatures
  into a `[]*parsedSigInfo`. Two list predicates relate them to Lean lists:

  * `ownKeys slots keys`: the `i`-th slot holds the `i`-th key, read-only
    (the bytes come from the data stack, which owns them read-only);
  * `ownInfos ptrs infos`: the `i`-th pointer points to a `parsedSigInfo`
    whose fields are the `i`-th Lean `ParsedSigInfo`, the signature bytes
    read-only (`ownInfo`).

  Each is built one element at a time at the end (the pop loops' `append`)
  and read by index (the key walk); `ownInfos_acc` also gives a wand that
  writes a new info back at the index (the walk caches parses there).

  Checked claims:
  * `ownKeys_nil`, `ownKeys_snoc`, `ownKeys_length`, `ownKeys_lookup`.
  * `ownInfos_nil`, `ownInfos_snoc`, `ownInfos_length`, `ownInfos_acc`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- A slice points-to gives its length fact and is kept. -/
theorem ownSlice_len_keep {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (s : GoSlice)
    (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢
      ⌜vs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len⌝ ∗ s ↦*{dq} vs :=
  (BI.and_intro (ownSlice_len s dq vs) .rfl).trans
    (BI.persistent_and_affinely_sep_left_mp.trans (BI.sep_mono_left BI.affinely_elim))

/-- The `i`-th slot holds the `i`-th key, read-only (module header). -/
noncomputable def ownKeys : List GoSlice → List (List UInt8) → IProp GF
  | [], [] => iprop(True)
  | sl :: sls, k :: ks => iprop(sl ↦*□ ofU8 k ∗ ownKeys sls ks)
  | _, _ => iprop(False)

/-- The key ownership is persistent. -/
instance ownKeys_persistent (sls : List GoSlice) (ks : List (List UInt8)) :
    Persistent (ownKeys (GF := GF) sls ks) := by
  induction sls generalizing ks with
  | nil => cases ks <;> unfold ownKeys <;> infer_instance
  | cons sl sls ih => cases ks <;> unfold ownKeys <;> infer_instance

/-- No slots hold no keys. -/
theorem ownKeys_nil : ⊢ ownKeys (GF := GF) [] [] := by
  unfold ownKeys; iintro; ipureintro; trivial

/-- Adding a slot holding a key at the end. -/
theorem ownKeys_snoc (sls : List GoSlice) (ks : List (List UInt8)) (sl : GoSlice)
    (k : List UInt8) :
    ownKeys (GF := GF) sls ks ∗ sl ↦*□ ofU8 k ⊢ ownKeys (sls ++ [sl]) (ks ++ [k]) := by
  induction sls generalizing ks with
  | nil =>
    cases ks with
    | nil =>
      simp only [List.nil_append]
      unfold ownKeys ownKeys
      iintro ⟨-, #H⟩
      isplitr
      · iexact H
      · ipureintro; trivial
    | cons k' ks => unfold ownKeys; iintro ⟨%H, -⟩; exact H.elim
  | cons sl' sls ih =>
    cases ks with
    | nil => unfold ownKeys; iintro ⟨%H, -⟩; exact H.elim
    | cons k' ks =>
      simp only [List.cons_append]
      unfold ownKeys
      iintro ⟨⟨#H1, #Hr⟩, #H⟩
      isplitr
      · iexact H1
      · iapply (ih ks); isplitr; iexact Hr; iexact H

/-- The slots and the keys have the same length. -/
theorem ownKeys_length (sls : List GoSlice) (ks : List (List UInt8)) :
    ownKeys (GF := GF) sls ks ⊢ ⌜sls.length = ks.length⌝ := by
  induction sls generalizing ks with
  | nil =>
    cases ks with
    | nil => unfold ownKeys; iintro -; ipureintro; rfl
    | cons k ks => unfold ownKeys; iintro %H; exact H.elim
  | cons sl sls ih =>
    cases ks with
    | nil => unfold ownKeys; iintro %H; exact H.elim
    | cons k ks =>
      unfold ownKeys
      iintro ⟨-, Hr⟩
      ihave %H := ih ks $$ Hr
      ipureintro; simp [H]

/-- The slot at index `i` holds the key at index `i`. -/
theorem ownKeys_lookup (sls : List GoSlice) (ks : List (List UInt8)) (i : Nat)
    (k : List UInt8) (h : ks[i]? = some k) :
    ownKeys (GF := GF) sls ks ⊢ ∃ sl, ⌜sls[i]? = some sl⌝ ∗ sl ↦*□ ofU8 k := by
  induction sls generalizing ks i with
  | nil => cases ks with
    | nil => simp at h
    | cons k' ks => unfold ownKeys; iintro %H; exact H.elim
  | cons sl sls ih =>
    cases ks with
    | nil => simp at h
    | cons k' ks =>
      unfold ownKeys
      iintro ⟨#H1, #Hr⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        iexists sl
        isplitr
        · ipureintro; rfl
        · iexact H1
      | succ i =>
        simp only [List.getElem?_cons_succ] at h ⊢
        iapply (ih ks i h)
        iexact Hr

variable [txscript.v2.parsedSigInfo.TypeAssumptions]

/-- The pointer points to a `parsedSigInfo` with the Lean info's fields, the
signature bytes read-only. -/
noncomputable def ownInfo (p : Loc) (info : ParsedSigInfo) : IProp GF :=
  iprop(∃ sl : GoSlice, p ↦ (txscript.v2.parsedSigInfo.mk sl info.parses info.parsed) ∗
    sl ↦*□ ofU8 info.signature)

/-- The `i`-th pointer points to the `i`-th info (module header). -/
noncomputable def ownInfos : List Loc → List ParsedSigInfo → IProp GF
  | [], [] => iprop(True)
  | p :: ps, i :: is => iprop(ownInfo p i ∗ ownInfos ps is)
  | _, _ => iprop(False)

/-- `ownInfos` of a non-empty list is its head's `ownInfo` and the rest. -/
theorem ownInfos_cons (p : Loc) (ps : List Loc) (i : ParsedSigInfo) (is : List ParsedSigInfo) :
    ownInfos (GF := GF) (p :: ps) (i :: is) = iprop(ownInfo p i ∗ ownInfos ps is) := rfl

/-- No pointers point to no infos. -/
theorem ownInfos_nil : ⊢ ownInfos (GF := GF) [] [] := by
  unfold ownInfos; iintro; ipureintro; trivial

/-- Adding a pointer to an info at the end. -/
theorem ownInfos_snoc (ps : List Loc) (is : List ParsedSigInfo) (p : Loc) (i : ParsedSigInfo) :
    ownInfos (GF := GF) ps is ∗ ownInfo p i ⊢ ownInfos (ps ++ [p]) (is ++ [i]) := by
  induction ps generalizing is with
  | nil =>
    cases is with
    | nil =>
      simp only [List.nil_append]
      unfold ownInfos ownInfos
      iintro ⟨-, H⟩
      iframe
    | cons i' is => unfold ownInfos; iintro ⟨%H, -⟩; exact H.elim
  | cons p' ps ih =>
    cases is with
    | nil => unfold ownInfos; iintro ⟨%H, -⟩; exact H.elim
    | cons i' is =>
      simp only [List.cons_append]
      rw [ownInfos_cons, ownInfos_cons]
      iintro ⟨⟨H1, Hr⟩, H⟩
      iframe
      iapply (ih is)
      iframe

/-- The pointers and the infos have the same length. -/
theorem ownInfos_length (ps : List Loc) (is : List ParsedSigInfo) :
    ownInfos (GF := GF) ps is ⊢ ⌜ps.length = is.length⌝ ∗ ownInfos ps is := by
  induction ps generalizing is with
  | nil =>
    cases is with
    | nil => unfold ownInfos; iintro H; iframe; ipureintro; rfl
    | cons i is => unfold ownInfos; iintro %H; exact H.elim
  | cons p ps ih =>
    cases is with
    | nil => unfold ownInfos; iintro %H; exact H.elim
    | cons i is =>
      rw [ownInfos_cons]
      iintro ⟨H1, Hr⟩
      ihave ⟨%H, Hr⟩ := ih is $$ Hr
      iframe
      ipureintro; simp [H]

/-- The pointer at index `j` points to the info at index `j`; writing a new
info through it gives the list with that index replaced. -/
theorem ownInfos_acc (ps : List Loc) (is : List ParsedSigInfo) (j : Nat) (i : ParsedSigInfo)
    (h : is[j]? = some i) :
    ownInfos (GF := GF) ps is ⊢ ∃ p, ⌜ps[j]? = some p⌝ ∗ ownInfo p i ∗
      (∀ i', ownInfo p i' -∗ ownInfos ps (is.set j i')) := by
  induction ps generalizing is j with
  | nil => cases is with
    | nil => simp at h
    | cons i'' is => unfold ownInfos; iintro %H; exact H.elim
  | cons p ps ih =>
    cases is with
    | nil => simp at h
    | cons i'' is =>
      rw [ownInfos_cons]
      iintro ⟨H1, Hr⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        iexists p
        isplitr
        · ipureintro; rfl
        iframe
        iintro %i' Hi
        simp only [List.set_cons_zero]
        rw [ownInfos_cons]
        iframe
      | succ j =>
        simp only [List.getElem?_cons_succ] at h ⊢
        ihave ⟨%p', %Hp, Hi, Hw⟩ := ih is j h $$ Hr
        iexists p'
        isplitr
        · ipureintro; exact Hp
        iframe
        iintro %i' Hi'
        simp only [List.set_cons_succ]
        rw [ownInfos_cons]
        iframe
        iapply Hw
        iexact Hi'

end

end Sig
end TxscriptEngine
end Perennial
