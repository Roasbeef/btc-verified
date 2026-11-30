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
| `Extras.lean` | `ExtrasConsistent`, `extrasChecker`, `PrevOutsAgree`, `ExtrasFacts`, `ownExtras` and the concrete `extrasRep sc`. |
| `Views.lean` | `lockTimeRep`, `sigRep`, `hashCacheRep`, `tapSigRep` over `extrasRep`. |
| `Tokenizer.lean` | `tokenizerRep`: `ownTokenizer` as a `TokenizerRep`. |
| `PrevOuts.lean` | `wpPrevOutsResolved` and its pure reading. |
| `Fetch.lean` | `FetcherSpec`, `wpFetchPrevOuts`, and its link to `ownPrevOuts`. |
| `EngineStruct.lean` | Struct points-to instances for `Engine` and `stack`. |
| `NewEngineEarly.lean`, `NewEngineFlags.lean` | The three `NewEngine` rejections proved so far. |
| `Audit.lean` | Axiom audit. |

Build with `lake build Txscript.Engine.Setup.Audit`.

## The concrete extras

`extrasRep sc` is the extras of the engine verifying input `sc.index` of
`sc.tx` spending `sc.spentOutputs` (a Lean `SpendContext`), in every way
`NewEngine` leaves the previous outputs and the hash cache: no witness
program (`prevOuts` nil), a witness program with a cache the caller passed
(only the signed input's entry fetched), and one without (every entry
fetched, a cache built when all resolve). Its ownership `ownExtras` holds,
read-only, the two existing views (`ownSigView`, `ownLockTimeView`), the
embedded transaction (`ownMsgTx` at `vm.tx`), the previous outputs
(`ownPrevOuts` of the entries the state records, whatever their
resolution), the hash cache (`nil` or built for the spend, and built for it
under a taproot context); in full the `scripts` field (the engine assigns it
between scripts) and the fields no handler reads (`opcodeIdx`,
`savedFirstStack`, `stepCallback`, the taproot context's `mustSucceed`); and
the pure facts `ExtrasFacts`: every resolved entry is its input's spent
output (`PrevOutsAgree`), and with a taproot context the state carries a
tapleaf hash and some input of the spend counts as spending a version 1
output. Its checker relation says the Lean checker is
`sc.signatureChecker annex leaf` for the state's annex and tapleaf hash
(`none` outside tapscript, which is the rule's base and witness v0 checker),
and that the Go values agree with the spend (`ExtrasConsistent`).

Which previous-output entries a signature handler reads is a precondition
of its theorem (witness v0: all of them when the cache is `nil`; tapscript:
the signed input's). `prevOutEntries_eq_allPrevOuts` and
`prevOutEntry_of_resolved` derive those preconditions from `PrevOutsAgree`
and the resolution of the entries.

The fetcher a caller passes to `NewEngine` is caller code: `FetcherSpec ii
lookup` assumes `FetchPrevOutput`, on a Go outpoint representing `op`,
returns `nil` when `lookup op = none` and otherwise a non-`nil` pointer to a
represented output `out` with `lookup op = some out`.

Checked claims:

* `lockTimeRep sc`, `sigRep sc`, `hashCacheRep sc`, `tapSigRep sc`: the four
  engine-extras interfaces hold of the concrete extras, for every spend and
  resolution of the previous outputs; `lockLink_of_checker` and
  `sigViewLink_of_checker` are the link fields.
* `prevOutEntries_eq_allPrevOuts`: agreeing entries, one per spent output
  and all resolved, are `allPrevOuts` of the spent outputs;
  `prevOutEntry_of_resolved`: a resolved agreeing entry holds its input's
  spent output.
* `tokenizerRep`, `ownTokenizerRep_of`: `ownTokenizer` is a `TokenizerRep`
  on every state, the freshly made tokenizer (ordinal `-1`) included.
* `ownExtras_persistentPart`: the concrete extras yield their read-only
  pieces and pure facts without being consumed.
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
