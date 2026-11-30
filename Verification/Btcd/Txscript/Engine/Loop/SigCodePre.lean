import Txscript.Engine.Loop.StepOfInv
import Txscript.Engine.Loop.CodeReach
import Txscript.Engine.Sig.Go.RefinesCheckSigLegacyProved

/-!
  # The script-code preconditions of the signature handlers

  The legacy and witness v0 signature handlers state, as preconditions on
  the Lean state, facts about the script code (the running script from the
  byte after the last executed code separator):

  * `RemovalFits code sig` and `LegacyProvedPre` (the proved legacy
    handlers): the signature is short, and the script code with the
    signature's canonical push removed is shorter than `2 ^ 31` bytes and
    tokenizes to its end;
  * `WitnessV0SigPre` and `MultiSigWitnessV0Pre`: the script code is not of
    the P2WPKH program shape.

  This module derives them from rule facts. Removal: when the running script
  tokenizes to its end (which `NewEngine`'s parse check establishes), the
  script code is a whole-token suffix of it (`CodeInv`, `CodeReach.lean`)
  and so tokenizes, the signature is a stack element of at most 520 bytes
  (`ElementsFit`, the rule's element-size invariant), and deleting its push,
  a single token, keeps the code tokenizing. P2WPKH shape: the executing
  signature opcode is a token reached from the script code (`CodeInv`), and
  from bytes of the P2WPKH shape only `OP_0` and `OP_DATA_20` are reached.

  Checked claims:
  * `removalFits_of_tokenize`: a tokenizing script code shorter than
    `2 ^ 31` bytes and a signature of at most `0xffff` bytes fit
    `RemovalFits`.
  * `legacyProvedPre_of`: `LegacyProvedPre` from a tokenizing running
    script shorter than `2 ^ 31` bytes, the script code reached from it,
    fitting stack elements, and the code separator within the script.
  * `isP2WPKHProgram_false_of_reaches`: Go bytes from which an opcode other
    than `OP_0` and `OP_DATA_20` is reached are not a P2WPKH program.
  * `witnessV0SigPre_of_count`, `multiSigWitnessV0Pre_of_count`: under
    `StepInv` and `CodeInv` for the executing token, after counting the
    opcode, the witness v0 preconditions hold of a signature opcode
    (`0xac` … `0xaf`).
  * `legacyProvedPre_of_count`: likewise for `LegacyProvedPre`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptSighash (isP2WPKHProgram)
open _root_.BtcVerified.Script (Context ExecState Token pushEncoding findAndDelete)
open _root_.BtcVerified.Script.Interpreter (countOpcode ElementsFit)

namespace TxscriptEngine

/-- A tokenizing script code shorter than `2 ^ 31` bytes and a signature of
at most `0xffff` bytes fit `RemovalFits`. -/
theorem removalFits_of_tokenize {code sig : List UInt8} (htok : (Token.tokenize code).isSome)
    (hlen : code.length < 2 ^ 31) (hsig : sig.length ≤ 0xffff) : Sig.RemovalFits code sig := by
  refine ⟨by omega, ?_, ?_⟩
  · have := _root_.BtcVerified.Script.findAndDelete_length_le code (pushEncoding sig)
    simp only [Sig.removeSignature]
    omega
  · simp only [Sig.removeSignature]
    exact tokenize_findAndDelete (pushEncoding_token hsig) htok

/-- Go bytes from which an opcode other than `OP_0` and `OP_DATA_20` is
reached (as Lean bytes) are not a P2WPKH program. -/
theorem isP2WPKHProgram_false_of_reaches [GooseExts] {b : List w8} {tail : List UInt8}
    {op : UInt8} (h : Reaches (toU8 b) (op :: tail)) (hop : op ≠ 0 ∧ op ≠ 0x14) :
    isP2WPKHProgram b = false := by
  cases hp : isP2WPKHProgram b
  · rfl
  · exfalso
    simp only [isP2WPKHProgram, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hl, h0⟩, h1⟩ := hp
    apply not_p2wpkhShape_of_reaches h hop
    refine ⟨by simpa using hl, ?_, ?_⟩
    · rw [List.getElem?_map, h0]; rfl
    · rw [List.getElem?_map, h1]; rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

variable {I : TokenizerRep GF} {X : ExtrasRep GF}

/-- `LegacyProvedPre` holds when the running script (the signature view's,
which is the context's) tokenizes, is shorter than `2 ^ 31` bytes and
reaches the script code, the code separator lies within it, and the stack
elements have at most 520 bytes. -/
theorem legacyProvedPre_of {S : SigRep X} {F : EngineFrame I.State X.State} {ctx : Context}
    {s : ExecState} (hs : toU8 (S.view F.extra).scriptBytes = ctx.script)
    (hcs : codeSepEnd s ≤ ctx.script.length) (htok : (Token.tokenize ctx.script).isSome)
    (hreach : Reaches ctx.script (ctx.script.drop (codeSepEnd s)))
    (hfit : ElementsFit s.stack) (hlen : ctx.script.length < 2 ^ 31) :
    Sig.LegacyProvedPre I S F ctx s := by
  refine ⟨?_, ?_⟩
  · unfold Sig.CodeSepInScript
    rw [← hs, TxscriptCrypto.length_toU8] at hcs
    exact hcs
  · intro pk sig rest hst _
    have hsig : sig.length ≤ 520 := hfit sig (by rw [hst]; simp)
    change Sig.RemovalFits ((toU8 (S.view F.extra).scriptBytes).drop (codeSepEnd s)) sig
    rw [hs]
    refine removalFits_of_tokenize (tokenize_of_reaches htok hreach) ?_ (by omega)
    simp only [List.length_drop]
    omega

/-- Under `StepInv` and `CodeInv` for the executing token, after counting
the opcode, `LegacyProvedPre` holds when the running script tokenizes, is
shorter than `2 ^ 31` bytes and is the signature view's, and the stack
elements have at most 520 bytes. -/
theorem legacyProvedPre_of_count {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} {s s1 : ExecState} {op : UInt8} {rest : List UInt8}
    (hinv : StepInv ctx s) (hci : CodeInv ctx rest s) (hc : countOpcode ctx op s = .ok s1)
    (hs : toU8 (S.view F.extra).scriptBytes = ctx.script)
    (htok : (Token.tokenize ctx.script).isSome) (hfit : ElementsFit s.stack)
    (hlen : ctx.script.length < 2 ^ 31) : Sig.LegacyProvedPre I S F ctx s1 := by
  obtain ⟨hs1, -, -⟩ := countOpcode_fields hc
  have hcse : codeSepEnd s1 = codeSepEnd s := by rw [hs1]; rfl
  have hst : s1.stack = s.stack := by rw [hs1]
  refine legacyProvedPre_of hs ?_ htok ?_ (hst ▸ hfit) hlen
  · rw [hcse]; exact hinv.codeSep
  · rw [hcse]; exact hci.2.1

/-- Under `StepInv` and `CodeInv` for the executing token `op :: tail`, after
counting the opcode, a signature opcode (`0xac` … `0xaf`) meets
`WitnessV0SigPre` when the signature view's running script is the
context's. -/
theorem witnessV0SigPre_of_count {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} {s s1 : ExecState} {op : UInt8} {tail : List UInt8}
    (hinv : StepInv ctx s) (hci : CodeInv ctx (op :: tail) s)
    (hc : countOpcode ctx op s = .ok s1) (hop : 0xac ≤ op.toNat ∧ op.toNat ≤ 0xaf)
    (hs : toU8 (S.view F.extra).scriptBytes = ctx.script) :
    Sig.WitnessV0SigPre I S F ctx s1 := by
  obtain ⟨hs1, -, -⟩ := countOpcode_fields hc
  have hcse : codeSepEnd s1 = codeSepEnd s := by rw [hs1]; rfl
  refine ⟨codeSepInScript_of_count hinv hc hs, ?_⟩
  change isP2WPKHProgram ((S.view F.extra).scriptBytes.drop (codeSepEnd s1)) = false
  apply isP2WPKHProgram_false_of_reaches (op := op) (tail := tail)
  · rw [TxscriptCrypto.toU8, List.map_drop]
    change Reaches ((toU8 (S.view F.extra).scriptBytes).drop (codeSepEnd s1)) (op :: tail)
    rw [hs, hcse]
    exact hci.2.2
  · constructor
    · intro h; rw [h] at hop; simp at hop
    · intro h; rw [h] at hop; simp at hop

/-- Under `StepInv` and `CodeInv` for the executing token, after counting the
opcode, a signature opcode meets `MultiSigWitnessV0Pre` when the signature
view's running script is the context's. -/
theorem multiSigWitnessV0Pre_of_count {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} {s s1 : ExecState} {op : UInt8} {tail : List UInt8}
    (hinv : StepInv ctx s) (hci : CodeInv ctx (op :: tail) s)
    (hc : countOpcode ctx op s = .ok s1) (hop : 0xac ≤ op.toNat ∧ op.toNat ≤ 0xaf)
    (hs : toU8 (S.view F.extra).scriptBytes = ctx.script) :
    Sig.MultiSigWitnessV0Pre I S F ctx s1 :=
  ⟨witnessV0SigPre_of_count hinv hci hc hop hs, (hinv.countOpcode hc).1⟩

end

end TxscriptEngine
end Perennial
