import Txscript.Engine.Sig.Go.NewBase
import Txscript.Sighash.WitnessV0
import Txscript.Tokenizer.Iterate

/-!
  # The dependencies of the signature-opcode triples

  The signature handlers call several pieces of code whose proofs belong to other
  workers. `SigDeps` takes each as a hypothesis, stated as a Texan triple (or,
  for the signature cache, a WP refinement) about the Go function value
  against a Lean function, so that the theorems of this directory hold as soon
  as the fields are discharged. Nothing here is an `axiom`.

  | Field | Go | Lean |
  | --- | --- | --- |
  | `removeSignature` | `removeSignature(script, sig)` (`findanddelete.go`), for a signature shorter than `2 ^ 63 - 5` bytes | `Sig.removeSignature` (`findAndDelete` of `pushEncoding`, and whether the length changed) |
  | `calcSignatureHash` | `calcSignatureHash(script, hashType, &vm.tx, idx)`, for a script code that tokenizes with fewer than `2 ^ 31` bytes | `Script.Sighash.legacy` |
  | `checkSignature` | `checkSignature(sigCache, c)` | returns the Boolean `verifySigCheck(c)` returns, with or without a cache |
  | `errorsAsScript`, `errorsAsEcdsa` | `errors.As(err, &scriptErr)` | true on a script `Error`, false on `errECDSAParse` |

  The `removeSignature` and `calcSignatureHash` fields carry the side
  conditions of their proved triples (`RemoveSignatureSpec`,
  `CalcSignatureHashSpec`), so both are discharged by proof
  (`removeSignatureSpec_proved`, `calcSignatureHashSpec_of` in
  `DepsProved.lean`); the legacy handlers establish the conditions.

  `calcWitnessSignatureHashRaw` is not a dependency: it is proved
  (`wpCalcWitnessSignatureHashRaw`) given the `SighashContracts`.

  The package variables the handlers read are bundled read-only in
  `ownSigGlobals`; `SigDeps.globals` says they hold their values (package
  initialization), with `errECDSAParse` a non-nil error.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Btcd.ScriptCrypto (halfOrderBytes groupOrderBytes)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- The package variables the signature handlers read, read-only:
`errECDSAParse`, the engine's `halfOrder`, `scriptcrypto.groupOrder` and
`scriptcrypto.halfOrder`, `binary.LittleEndian` and `errSigHashInputIndex`. -/
noncomputable def ownSigGlobals (ecdsaErr : GoInterface) (le : encoding.binary.littleEndian)
    (errIdx : GoInterface) : IProp GF :=
  iprop(ownParseGlobals ecdsaErr ∗
    globalAddr scriptcrypto.halfOrder ↦□ (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) ∗
    globalAddr encoding.binary.LittleEndian ↦□ le ∗
    globalAddr txscript.v2.errSigHashInputIndex ↦□ errIdx)

/-- The global ownership is persistent. -/
instance ownSigGlobals_persistent (ecdsaErr : GoInterface) (le : encoding.binary.littleEndian)
    (errIdx : GoInterface) : Persistent (ownSigGlobals GF ecdsaErr le errIdx) := by
  unfold ownSigGlobals; infer_instance

/-- The specification of `removeSignature(script, sig)` on read-only slices,
for a signature shorter than `2 ^ 63 - 5` bytes: it returns the script with
every push of the signature removed, read-only, and whether anything was
removed. -/
def RemoveSignatureSpec : Prop :=
  ∀ (sub sig : GoSlice) (code s : List w8), s.length + 5 < 2 ^ 63 →
    {{ (sub ↦*□ code ∗ sig ↦*□ s : IProp GF) }}
      (App (App (Val #(functions txscript.v2.removeSignature [])) (Val #sub)) (Val #sig))
    {{ (r : GoSlice) (m : Bool), RET (PairV #r #m);
        r ↦*□ ofU8 (Sig.removeSignature (toU8 code) (toU8 s)).1 ∗
        ⌜m = (Sig.removeSignature (toU8 code) (toU8 s)).2⌝ }}

/-- The specification of `calcSignatureHash(script, hashType, tx, idx)` on a
read-only script code that tokenizes to its end with fewer than `2 ^ 31`
bytes, for an index naming an input of the represented transaction: it
returns the legacy sighash, read-only. -/
def CalcSignatureHashSpec : Prop :=
  ∀ (sub : GoSlice) (code : List w8) (ht : w32) (txl : Loc) (tx : _root_.BtcLean.Tx) (idx : w64),
    code.length < 2 ^ 31 → (_root_.BtcLean.Script.Token.tokenize (toU8 code)).isSome →
    0 ≤ sint.Z idx → (sint.Z idx).toNat < tx.body.inputs.val.length →
    {{ (sub ↦*□ code ∗ TxscriptSighash.ownMsgTx txl tx : IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash [])) (Val #sub))
        (Val #ht)) (Val #txl)) (Val #idx))
    {{ (h : GoSlice), RET #h; h ↦*□ ofU8 (_root_.BtcLean.Script.Sighash.legacy (toU8 code) tx
        (sint.Z idx).toNat (UInt32.ofBitVec ht)).bytes }}

/-- **The dependencies of the signature handlers** (module header). -/
structure SigDeps where
  /-- The value of `errECDSAParse`. -/
  ecdsaErr : GoInterface
  /-- The value of `binary.LittleEndian`. -/
  le : encoding.binary.littleEndian
  /-- The value of `errSigHashInputIndex`. -/
  errIdx : GoInterface
  /-- `errECDSAParse` is a non-nil error. -/
  ecdsaErr_ne_nil : ecdsaErr ≠ interface.nil
  /-- The package variables hold their values (package initialization). -/
  globals : ⊢ ownSigGlobals GF ecdsaErr le errIdx
  /-- `removeSignature` meets its specification (`RemoveSignatureSpec`). -/
  removeSignature : RemoveSignatureSpec GF
  /-- `calcSignatureHash` meets its specification (`CalcSignatureHashSpec`). -/
  calcSignatureHash : CalcSignatureHashSpec GF
  /-- `errors.As(err, &scriptErr)` on a script `Error` value returns true
  (Perennial's `errors.As.spec`, first-match case). -/
  errorsAsScript : ∀ (code : w64) (d : GoString) (l : Loc) (v : txscript.v2.Error),
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As []))
        (Val #(interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk code d))))
        (Val #(interface.mkOk (go.GoType.PointerType txscript.v2.Error.ty) #l)))
    {{ RET #true; ∃ v' : txscript.v2.Error, l ↦ v' }}
  /-- `errors.As(errECDSAParse, &scriptErr)` returns false (an `errors.New`
  value is not a script `Error`; Perennial's `errors.As.spec`, no-match case). -/
  errorsAsEcdsa : ∀ (l : Loc) (v : txscript.v2.Error),
    {{ (l ↦ v : IProp GF) }}
      (App (App (Val #(functions errors.As [])) (Val #ecdsaErr))
        (Val #(interface.mkOk (go.GoType.PointerType txscript.v2.Error.ty) #l)))
    {{ RET #false; l ↦ v }}
  /-- `checkSignature(sigCache, c)` behaves as `verifySigCheck(c)`, whether or
  not a cache is present: every weakest precondition of `verifySigCheck(c)`
  with a Boolean result satisfying `Φ` is one of `checkSignature(sc, c)`. -/
  checkSignature : ∀ (sc c : Loc) (Φ : Bool → IProp GF),
    WP (App (Val #(functions txscript.v2.verifySigCheck [])) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }} ⊢
      WP (App (App (Val #(functions txscript.v2.checkSignature [])) (Val #sc)) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }}

end

end Sig
end TxscriptEngine
end Perennial
