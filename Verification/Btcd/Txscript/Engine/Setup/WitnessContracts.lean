import Txscript.Engine.Setup.WitnessParse
import Txscript.Engine.Setup.EngineStruct
import Txscript.Engine.Compare

/-!
  # What the witness-program triples assume

  `buildWitnessProgram` and `verifyWitnessProgram` call helpers of
  `standard.go`. Each is stated here as a triple,
  against the Lean transcription of its Go source in `WitnessParse.lean`,
  whose agreement with the Lean rule is proved there. Nothing here is an
  `axiom`; every theorem that uses one takes it as a hypothesis.

  The snapshot now translates the `standard.go` helpers (from fork commit
  `aa707e2`), and `WitnessContractsProved.lean` proves every contract below
  from the translated bodies. `NewEngine` builds its canonical push with
  `canonicalDataPushScript` (`CanonicalPush.lean`), not the script builder.

  * `IsScriptHashScriptContract`: `isScriptHashScript(s)` returns
    `goIsScriptHash` of the bytes.
  * `IsWitnessProgramScriptContract`: `isWitnessProgramScript(s)` returns
    whether `goWitnessProgramInfo` of the bytes succeeds.
  * `ExtractWitnessProgramInfoContract`: on a read-only script that
    `goWitnessProgramInfo` accepts, `extractWitnessProgramInfo(s)` returns
    the version, a read-only slice holding the program, and `true`.
  * `IsAnnexedWitnessContract`, `ExtractAnnexContract`:
    `isAnnexedWitness(w)` returns `goIsAnnexed` of the elements, and on an
    annexed witness `extractAnnex(w)` returns its last element and `nil`.
  * `PayToPubKeyHashScriptContract`: on a 20-byte hash,
    `payToPubKeyHashScript(h)` returns a fresh slice holding
    `goPayToPubKeyHash h` and `nil`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- A witness slice whose elements are, read-only, the byte strings `ws`. -/
def ownWitnessItems (sl : GoSlice) (ws : List (List UInt8)) : IProp GF :=
  iprop(∃ items : List GoSlice, sl ↦*□ items ∗ ⌜items.length = ws.length⌝ ∗
    [∗list] item ∈ items.zip ws, item.1 ↦*□ ofU8 item.2)

instance ownWitnessItems_persistent (sl : GoSlice) (ws : List (List UInt8)) :
    Persistent (ownWitnessItems (GF := GF) sl ws) := by
  unfold ownWitnessItems; infer_instance

/-- `isScriptHashScript(s)` returns `goIsScriptHash` of the slice's bytes and
leaves the slice unchanged. -/
def IsScriptHashScriptContract : Prop :=
  ∀ (s : GoSlice) (d : List w8) (dq : DFrac),
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.isScriptHashScript [])) (Val #s))
    {{ RET #(goIsScriptHash (toU8 d)); s ↦*{dq} d }}

/-- `isWitnessProgramScript(s)` returns whether `goWitnessProgramInfo`
accepts the slice's bytes, and leaves the slice unchanged. -/
def IsWitnessProgramScriptContract : Prop :=
  ∀ (s : GoSlice) (d : List w8) (dq : DFrac),
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.isWitnessProgramScript [])) (Val #s))
    {{ RET #((goWitnessProgramInfo (toU8 d)).isSome); s ↦*{dq} d }}

/-- On a read-only script that `goWitnessProgramInfo` reads as version `v`
and program `p`, `extractWitnessProgramInfo(s)` returns `v`, a read-only
slice holding `p`, and `true`. -/
def ExtractWitnessProgramInfoContract : Prop :=
  ∀ (s : GoSlice) (d : List w8) (v : Nat) (p : List UInt8),
    goWitnessProgramInfo (toU8 d) = some (v, p) →
    {{ (s ↦*□ d : IProp GF) }}
      (App (Val #(functions txscript.v2.extractWitnessProgramInfo [])) (Val #s))
    {{ (r : GoSlice), RET (PairV (PairV #(W64 v) #r) #true); r ↦*□ ofU8 p }}

/-- `isAnnexedWitness(w)` returns `goIsAnnexed` of the witness elements. -/
def IsAnnexedWitnessContract : Prop :=
  ∀ (sl : GoSlice) (ws : List (List UInt8)),
    {{ (ownWitnessItems sl ws : IProp GF) }}
      (App (Val #(functions txscript.v2.isAnnexedWitness [])) (Val #sl))
    {{ RET #(goIsAnnexed ws); True }}

/-- On an annexed witness, `extractAnnex(w)` returns its last element (a
read-only slice holding it) and `nil`. -/
def ExtractAnnexContract : Prop :=
  ∀ (sl : GoSlice) (ws : List (List UInt8)) (a : List UInt8),
    goIsAnnexed ws = true → ws.getLast? = some a →
    {{ (ownWitnessItems sl ws : IProp GF) }}
      (App (Val #(functions txscript.v2.extractAnnex [])) (Val #sl))
    {{ (r : GoSlice), RET (PairV #r #interface.nil); r ↦*□ ofU8 a }}

/-- On a 20-byte hash, `payToPubKeyHashScript(h)` returns a fresh slice
holding `goPayToPubKeyHash h` and `nil`, and leaves the hash unchanged. -/
def PayToPubKeyHashScriptContract : Prop :=
  ∀ (s : GoSlice) (d : List w8) (dq : DFrac), d.length = 20 →
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.payToPubKeyHashScript [])) (Val #s))
    {{ (r : GoSlice), RET (PairV #r #interface.nil);
        r ↦* ofU8 (goPayToPubKeyHash (toU8 d)) ∗ s ↦*{dq} d }}


end

end
end Setup
end TxscriptEngine
end Perennial
