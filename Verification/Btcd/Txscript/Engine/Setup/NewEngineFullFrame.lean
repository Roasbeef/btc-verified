import Txscript.Engine.Setup.NewEngineFullRule
import Txscript.Engine.Setup.Tokenizer

/-!
  # The frame `NewEngine` leaves

  `NewEngineFrame` lists the Go-side values of the engine `NewEngine` returns
  (`NewEngineFull.lean`): the mode fields (flag word, script version, P2SH
  bit, index of the first script to run, witness version and program as
  `recordedProgram` gives them, no taproot context, the stacks' minimal-data
  flags clear), the fresh tokenizer over the first script, and the extras
  (no annex and no tapleaf hash, the previous-output entries of
  `expectedEntries`, the caller's signature and hash caches, index and
  amount), and the checks it made (both scripts within 10,000 bytes and
  parsing, a push-only scriptSig under the P2SH bit, `buildWitnessProgram`
  succeeding under the witness flag). `WitnessModeRel` is the witness part: no program means a `nil`
  program slice and version 0; a recorded program means its version, its
  bytes, and a non-`nil` slice.

  Checked claims: none; this module fixes a type and a relation.
-/

namespace Perennial
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)

namespace TxscriptEngine
namespace Setup

/-- The witness fields of an engine mode for a recorded program: none means a
`nil` program slice and version 0; `(v, p)` means version `v`, the program
bytes `p` and a non-`nil` slice. -/
def WitnessModeRel [GooseExts] (o : Option (Nat × List UInt8)) (m : EngineMode) : Prop :=
  match o with
  | none => m.witnessProgram = slice.nil ∧ m.witnessVersion = W64 0
  | some (v, p) => m.witnessVersion = W64 v ∧ m.witnessProgramBytes = ofU8 p ∧
      m.witnessProgram ≠ slice.nil

/-- Every input's previous outpoint resolves through the fetcher. -/
def AllResolve (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (tx : _root_.BtcLean.Tx) : Prop :=
  ∀ inp ∈ tx.body.inputs.val, (lookup inp.prevout).isSome

/-- When every lookup resolves, the lookups are the previous outputs of some
list of spent outputs, one per input. -/
theorem inputLookups_allResolve
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (tx : _root_.BtcLean.Tx) (h : AllResolve lookup tx) :
    ∃ spent : List _root_.BtcLean.TxOut, spent.length = tx.body.inputs.val.length ∧
      inputLookups lookup tx = TxscriptSighash.allPrevOuts spent := by
  unfold AllResolve at h
  unfold inputLookups TxscriptSighash.allPrevOuts
  generalize tx.body.inputs.val = L at h ⊢
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨s, hs, he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (h i (List.mem_cons_self))
    exact ⟨o :: s, by simp [hs], by simp [ho, he]⟩

/-- With a recorded program, the signed input's entry is its lookup. -/
theorem expectedEntries_signed (program : Option (Nat × List UInt8)) (cp : Bool)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (tx : _root_.BtcLean.Tx) (k : Nat) (inp : _root_.BtcLean.TxIn)
    (hp : program ≠ none) (hinp : tx.body.inputs.val[k]? = some inp) :
    (expectedEntries program cp lookup tx k inp)[k]? = some (lookup inp.prevout) := by
  have hk := (List.getElem?_eq_some_iff.mp hinp).1
  rcases program with _ | ⟨v, p⟩
  · exact absurd rfl hp
  unfold expectedEntries
  cases cp
  · simp [inputLookups, hinp]
  · simp [onlyLookup, hk]

/-- The Go-side values of the engine `NewEngine` returns for the scriptSig
`sig`, the scriptPubKey bytes `pkBytes`, the flag word `word`, whether the input has
a witness, the caller's caches, index and amount, the fetcher's lookups, the
transaction and the signed input (module header). -/
structure NewEngineFrame [GooseExts] (word : w32) (sig : List UInt8) (pkBytes : List w8)
    (hasWitness : Bool) (sigCachePtr hashCachePtr : Loc) (idx amount : w64)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (tx : _root_.BtcLean.Tx) (inp : _root_.BtcLean.TxIn)
    (F : EngineFrame TokenizerState ExtrasState) : Prop where
  /-- The flag word is the caller's. -/
  flags : F.mode.flags = word
  /-- The script version is 0. -/
  version : F.mode.version = W16 0
  /-- The P2SH bit: the P2SH flag and a P2SH scriptPubKey. -/
  bip16 : F.mode.bip16 = (hasFlagBit word flagBip16 &&
    _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes))
  /-- The first script to run: the scriptPubKey (index 1) for an empty
  scriptSig, the scriptSig (index 0) otherwise. -/
  scriptIdx : F.mode.scriptIdx = if sig = [] then W64 1 else W64 0
  /-- The witness fields hold the recorded program. -/
  witness : WitnessModeRel (recordedProgram word sig (toU8 pkBytes) hasWitness) F.mode
  /-- No taproot context. -/
  taprootCtx : F.mode.taprootCtx = null
  /-- The data stack checks minimal numbers exactly when the MINIMALDATA bit
  is set. -/
  dstackMinimal : F.mode.dstackMinimal = hasFlagBit word flagMinimalData
  /-- The alt stack checks minimal numbers exactly when the MINIMALDATA bit
  is set. -/
  astackMinimal : F.mode.astackMinimal = hasFlagBit word flagMinimalData
  /-- A fresh tokenizer over the first script. -/
  tok : F.tok = TokenizerState.init (W16 0) (ofU8 (firstScript sig (toU8 pkBytes)))
  /-- No annex. -/
  annex : F.extra.annex = none
  /-- No tapleaf hash. -/
  leaf : F.extra.leaf = none
  /-- The previous-output entries, by case. -/
  prevOuts : F.extra.prevOutEntries =
    expectedEntries (recordedProgram word sig (toU8 pkBytes) hasWitness)
      (decide (hashCachePtr ≠ null)) lookup tx (sint.Z idx).toNat inp
  /-- The caller's hash cache is kept without a recorded program, and when
  one was passed. -/
  hashCache : (recordedProgram word sig (toU8 pkBytes) hasWitness = none ∨ hashCachePtr ≠ null) →
    F.extra.sig.hashCache = hashCachePtr
  /-- The caller's signature cache. -/
  sigCache : F.extra.sig.sigCache = sigCachePtr
  /-- The input index. -/
  txIdx : F.extra.sig.txIdx = idx
  /-- The input amount. -/
  inputAmount : F.extra.sig.inputAmount = amount
  /-- The scriptSig is within 10,000 bytes and parses. -/
  sigChecked : sig.length ≤ 10000 ∧ (_root_.BtcLean.Script.Token.tokenize sig).isSome = true
  /-- The scriptPubKey is within 10,000 bytes and parses. -/
  pkChecked : (toU8 pkBytes).length ≤ 10000 ∧
    (_root_.BtcLean.Script.Token.tokenize (toU8 pkBytes)).isSome = true
  /-- Under the P2SH bit the scriptSig is push-only. -/
  pushOnly : F.mode.bip16 = true → _root_.BtcLean.Script.isPushOnly sig = true
  /-- Under the witness flag, `buildWitnessProgram` succeeded with the
  recorded program. -/
  built : hasFlagBit word flagWitness = true →
    buildOutcome F.mode.bip16 sig (toU8 pkBytes) hasWitness =
      .ok (recordedProgram word sig (toU8 pkBytes) hasWitness)
  /-- The signature view's script bytes are the first script's. -/
  scriptBytes : F.extra.sig.scriptBytes = ofU8 (firstScript sig (toU8 pkBytes))
  /-- The first script is not empty. -/
  nonempty : firstScript sig (toU8 pkBytes) ≠ []
  /-- With a recorded program and no cache passed, the engine holds a cache
  (built for the spend) when every previous outpoint resolves. -/
  cacheBuilt : recordedProgram word sig (toU8 pkBytes) hasWitness ≠ none →
    hashCachePtr = null → AllResolve lookup tx → F.extra.sig.hashCache ≠ null

end Setup
end TxscriptEngine
end Perennial
