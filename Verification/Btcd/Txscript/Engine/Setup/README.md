# Engine setup: the concrete representation and `NewEngine`

The opcode-handler theorems of `Engine/` are stated over abstract
interfaces: a tokenizer `TokenizerRep`, engine extras `ExtrasRep`, and the
views `LockTimeRep`, `SigRep`, `HashCacheRep` and `TapSigRep` over them. This
directory gives each one a concrete instance over the fork's real `Engine`
struct (snapshot of fork commit `520cb47`), proves the previous-output
helpers `NewEngine` calls, and proves the first three rejections of
`NewEngine` itself.

| Module | Content |
| --- | --- |
| `ExtrasState.lean` | `ExtrasState`: the Go values and Lean checker inputs the concrete extras track. |
| `Extras.lean` | `ExtrasConsistent`, `extrasChecker`, `ownExtras` and the concrete `extrasRep sc full`. |
| `Views.lean` | `lockTimeRep`, `sigRep`, `hashCacheRep`, `tapSigRep` over `extrasRep`. |
| `Tokenizer.lean` | `tokenizerRep`: `ownTokenizer` as a `TokenizerRep`. |
| `PrevOuts.lean` | `wpPrevOutsResolved` and its pure reading. |
| `Fetch.lean` | `FetcherSpec`, `wpFetchPrevOuts`, and its link to `ownPrevOuts`. |
| `EngineStruct.lean` | Struct points-to instances for `Engine` and `stack`. |
| `NewEngineEarly.lean`, `NewEngineFlags.lean` | The three `NewEngine` rejections proved so far. |
| `Audit.lean` | Axiom audit. |

Build with `lake build Txscript.Engine.Setup.Audit`.

## The concrete extras

`extrasRep sc full` is the extras of the engine verifying input `sc.index` of
`sc.tx` spending `sc.spentOutputs` (a Lean `SpendContext`). Its ownership
`ownExtras` holds, read-only, the two existing views (`ownSigView`,
`ownLockTimeView`), the embedded transaction (`ownMsgTx` at `vm.tx`), the
previous outputs (`ownPrevOuts` of the entries the state records), the hash
cache (`nil` or built for the spend, and built for it under a taproot
context), and in full the fields no handler reads (`opcodeIdx`,
`savedFirstStack`, `stepCallback`, the taproot context's `mustSucceed`).
With `full` it also records that every previous output is resolved. Its
checker relation says the Lean checker is `sc.signatureChecker annex (some
leaf)` for the state's annex and tapleaf hash, and that the Go values agree
with the spend (`ExtrasConsistent`).

The views assume what their statements require of every extras state:
`sigRep` (and so `hashCacheRep` and `tapSigRep`) is over the fully resolved
mode, and `tapSigRep` assumes that some input of the spend counts as spending
a version 1 output.

The fetcher a caller passes to `NewEngine` is caller code: `FetcherSpec ii
lookup` assumes `FetchPrevOutput`, on a Go outpoint representing `op`,
returns `nil` when `lookup op = none` and otherwise a non-`nil` pointer to a
represented output `out` with `lookup op = some out`.

Checked claims:

* `lockTimeRep sc full`, `sigRep sc`, `hashCacheRep sc`, `tapSigRep sc hv1`:
  the four engine-extras interfaces hold of the concrete extras;
  `lockLink_of_checker` and `sigViewLink_of_checker` are the link fields.
* `tokenizerRep`, `ownTokenizerRep_of`: `ownTokenizer` is a `TokenizerRep`
  on every state, the freshly made tokenizer (ordinal `-1`) included.
* `ownExtras_persistentPart`: the concrete extras yield their read-only
  pieces without being consumed.
* `wpPrevOutsResolved`: `prevOutsResolved` returns whether the slice has one
  entry per input and none is `nil`; `resolved_iff_allPrevOuts`: for entries
  `nil` exactly where unresolved, that holds exactly when every entry is
  resolved and there is one per input.
* `wpFetchPrevOuts`: for a fetcher meeting `FetcherSpec`, `fetchPrevOuts`
  returns one fetched entry per input; `wpFetchPrevOuts_nil`: a `nil`
  fetcher gives the `nil` slice; `fetched_ownPrevOuts`,
  `fetched_resolved`: fetched entries are previous-output entries, and
  `prevOutsResolved` of them holds exactly when the lookups resolve every
  input.
* `Engine_fields`, `stack_fields`: struct points-tos split into fields.
* `wpNewEngine_invalidIndex`: an index naming no input is rejected, as the
  Lean rule rejects it (`scriptCheck_of_length_le_index`).
* `wpNewEngine_emptyScripts`: an empty scriptSig with an empty scriptPubKey
  is rejected; `verifyScript_nil_nil`: the Lean rule fails that spend with
  `evalFalse`.
* `wpNewEngine_invalidFlags`: the clean-stack flag without the P2SH and
  witness flags is rejected.

Not yet proved here: the rest of `NewEngine` (the push-only and P2SH checks,
script size and parse checks, witness-program detection, the tokenizer, the
stacks and the hash cache built with `wpNewTxSigHashes`), the triple
establishing `ownEngine` with these instances in the initial state, and
`verifyWitnessProgram`.

Why it matters: every opcode refinement theorem is conditional on an
instance of its interfaces. Exhibiting the instances over the real engine
struct shows those conditions can be met, and fixes the representation the
`NewEngine` and `Step` proofs establish and maintain, on the way to the
statement that the fork's script engine agrees with `scriptCheck`, the
script judgment the fork-choice stack's block validity uses.
