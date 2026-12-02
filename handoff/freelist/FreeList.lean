import TxscriptGoose
import Perennial.Golang.Theory
import Perennial.Golang.Theory.Chan.Idioms.Bag

/-!
  # wire's scratch-buffer free list as a bag channel

  `wire/v2` serializes integers through 8-byte scratch buffers taken from a
  package-level free list (`common.go`):

  ```go
  type binaryFreeList chan []byte
  var binarySerializer binaryFreeList = make(chan []byte, binaryFreeListMaxItems)
  func (l binaryFreeList) Borrow() []byte {
      var buf []byte
      select {
      case buf = <-l:
      default:
          buf = make([]byte, 8)
      }
      return buf[:8]
  }
  func (l binaryFreeList) Return(buf []byte) {
      select {
      case l <- buf:
      default:
      }
  }
  ```

  The channel is specified with Perennial's bag idiom
  (`Perennial/Golang/Theory/Chan/Idioms/Bag.lean`): every slice in it
  satisfies `freeBuf`, ownership of its contents and of its capacity, with a
  capacity of at least 8, so `buf[:8]` stays inside the capacity.
  `FreeListGlobals` is the package state: `binarySerializer` holds, read-only,
  a channel with that invariant. `wpWireVarsInit` proves that the generated
  initialiser (`make(chan []byte, binaryFreeListMaxItems)`, 1024) leaves it.

  The bag idiom and Perennial's channel specifications are stated for
  `HeapGS HasLC.hasLC`, the instance its adequacy theorem `goose_adequacy`
  allocates, so this module fixes it.

  Checked claims:
  * `bag_nb_recv_au`: a non-blocking receive from a bag channel hands the
    received value's predicate to the receiver.
  * `wpWireVarsInit`: the initialiser of `binarySerializer` leaves
    `FreeListGlobals`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode OFE
open github_com.btcsuite.btcd

section bag
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- **A bag channel's non-blocking receive** (a `select` receive case with a
`default`): a receive that completes (a buffered value, or a waiting sender)
takes the value's `P v` out of the invariant and hands it to `Φ v true`; one
that cannot completes nothing. Paying one later credit. -/
theorem bag_nb_recv_au (γ : ChanNames) (ch : Loc) (P : V → IProp GF)
    (Φ : V → Bool → IProp GF) :
    ⊢ £ 1 -∗ isChanBag γ ch P -∗ (∀ v, P v -∗ Φ v true) -∗
      nonblockingRecvAuInner γ V Φ := by
  rw [isChanBag_unseal]; unfold isChanBagDef nonblockingRecvAuInner
  iintro Hlc1 ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc1 Hi with Hi
  unfold chanBagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  rcases s with buff | _ | _ | _ | _ | _ | _
  all_goals dsimp only
  case Buffered =>
    rcases buff with _ | ⟨v, rest⟩
    · dsimp only
      itrivial
    · dsimp only
      icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc Hi] with -
      · inext; iexists .Buffered rest
        dsimp only
        iframe Hoc
        iexact Hi
      imodintro
      iapply HΦ $$ HP
  case SndPending v =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; dsimp only; iframe Hoc
    imodintro
    iapply HΦ $$ Hi
  all_goals first | itrivial | (iexfalso; iexact Hi)

end bag

namespace TxscriptInit

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics]

/-- **A buffer the free list may hold**: a byte slice owned whole, its
elements and its capacity, with a capacity of at least 8. -/
noncomputable def freeBuf (s : GoSlice) : IProp GF :=
  iprop(∃ bs : List w8, s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ⌜8 ≤ sint.Z s.cap⌝)

/-- **The free list's package state**: `binarySerializer` holds, read-only, a
channel every element of which is a `freeBuf`. -/
noncomputable def FreeListGlobals : IProp GF :=
  iprop(∃ (ch : Loc) (γ : ChanNames), globalAddr wire.v2.binarySerializer ↦□ ch ∗
    isChanBag γ ch (freeBuf (GF := GF)))

instance freeListGlobals_persistent : Persistent (FreeListGlobals (GF := GF)) := by
  unfold FreeListGlobals; infer_instance

variable [wire.v2.binaryFreeList.TypeAssumptions]

/-- The generated initialiser of `binarySerializer`,
`make(chan []byte, binaryFreeListMaxItems)`, leaves `FreeListGlobals`. -/
theorem wpWireVarsInit
    [FuncUnfold wire.v2.spendPathVarsInit [] wire.v2.spendPathVarsInit.impl] :
    {{ (globalAddr wire.v2.binarySerializer ↦ (zero_val wire.v2.binaryFreeList) : IProp GF) }}
      (App (Val #(functions wire.v2.spendPathVarsInit [])) (Val #()))
    {{ RET #(); FreeListGlobals (GF := GF) }} := by
  wp_start as Hbs
  wp_auto
  wp_apply (chan.wp_make2 (V := GoSlice) (W64 1024)) as %ch %γ ⟨#Hch, %hcap, Hoc⟩
  · ipureintro; decide
  wp_auto
  have hs : (if (W64 1024 : w64) = W64 0 then ChanState.Idle
      else ChanState.Buffered ([] : List GoSlice)) = ChanState.Buffered [] := by decide
  rw [hs]
  imod (start_bag (freeBuf (GF := GF)) (ChanState.Buffered []) ch γ trivial) $$ Hch Hoc
    with #Hbag
  ipersist Hbs
  iapply HΦ
  unfold FreeListGlobals
  iexists ch, γ
  iframe #

end
end TxscriptInit
end Perennial
