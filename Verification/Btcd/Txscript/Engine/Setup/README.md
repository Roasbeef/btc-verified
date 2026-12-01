# Engine setup: the concrete representation and `NewEngine`

The opcode-handler theorems of `Engine/` are stated over abstract
interfaces: a tokenizer `TokenizerRep`, engine extras `ExtrasRep`, and the
views `LockTimeRep`, `SigRep`, `HashCacheRep` and `TapSigRep` over them. This
directory gives each one a concrete instance over the fork's real `Engine`
struct (snapshot of fork commit `53dda0b`), proves the previous-output
helpers `NewEngine` calls, the whole `NewEngine` triple (`wpNewEngine`) and
`verifyWitnessProgram` (`wpVerifyWitnessProgram`). The first sections cover the
representation and the first three `NewEngine` rejections; the later ones the
rest.

| Module | Content |
| --- | --- |
| `ExtrasState.lean` | `ExtrasState`: the Go values and Lean checker inputs the concrete extras track. |
| `Extras.lean` | `ExtrasConsistent`, `extrasChecker`, `PrevOutsAgree`, `ExtrasFacts`, `ownExtras` and the concrete `extrasRep sc`. |
| `Views.lean` | `lockTimeRep`, `sigRep`, `hashCacheRep`, `tapSigRep` over `extrasRep`. |
| `Tokenizer.lean` | `tokenizerRep`: `ownTokenizer` as a `TokenizerRep`. |
| `PrevOuts.lean` | `wpPrevOutsResolved` and its pure reading. |
| `Fetch.lean` | `FetcherSpec`, `wpFetchPrevOuts`, and its link to `ownPrevOuts`. |
| `EngineStruct.lean` | Struct points-to instances for `Engine` and `stack`. |
| `NewEngineEarly.lean`, `NewEngineFlags.lean` | The first three `NewEngine` rejections. |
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
resolution; an unresolved entry is the `nil` pointer), the hash cache (`nil` or built for the spend, under a
taproot context as well); in full the `scripts` field (the engine assigns it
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

The rest of `NewEngine`, the triple establishing `ownEngine` with these
instances in the initial state, and `verifyWitnessProgram` are in the sections
below.

Why it matters: every opcode refinement theorem is conditional on an
instance of its interfaces. Exhibiting the instances over the real engine
struct shows those conditions can be met, and fixes the representation the
`NewEngine` and `Step` proofs establish and maintain, on the way to the
statement that the fork's script engine agrees with `scriptCheck`, the
script judgment the fork-choice stack's block validity uses.

## `NewEngine` script checks and witness programs

| Module | Content |
| --- | --- |
| `WitnessParse.lean` | Lean transcriptions of the `standard.go` template tests and their equality with the rule's tests. |
| `NewEngineRule.lean` | The rule fails every spend `NewEngine`'s size, parse, P2SH push-only and native-malleation checks reject. |
| `WitnessContracts.lean` | Contracts for the `standard.go` helpers, stated against the transcriptions. |
| `WitnessContractsProved.lean` | The `standard.go` contracts (and the sighash code's three template tests) proved from the translated bodies. |
| `CanonicalPush.lean` | `canonicalDataPushScript`, the canonical push `NewEngine` compares a nested scriptSig with. |
| `WitnessDetect.lean` | `IsWitnessProgram`, `ExtractWitnessProgramInfo`. |
| `WitnessBuild.lean` | `buildOutcome` and `wpBuildWitnessProgram`. |
| `WitnessRule.lean` | `buildWitnessProgram` rejections are rule failures; nested detection from the final push agrees with the stack top. |
| `WitnessFetch.lean` | `fetchInputPrevOut`. |
| `WitnessStack.lean` | `setStack`, `Engine.SetStack`. |
| `WitnessKeySpend.lean` | `verifyTaprootKeySpend` and its agreement with `checkSchnorrSignature`. |
| `WitnessAudit.lean` | Axiom audit (`lake build Txscript.Engine.Setup.WitnessAudit`). |

The helpers of `standard.go` are stated as triples against Lean
transcriptions of the Go source (`WitnessContracts.lean`), and the
transcriptions are proved equal to the rule's `witnessProgram?`,
`isPayToScriptHash`, `Taproot.annex?`, `payToWitnessKeyHashScript` and
`pushEncoding` (`WitnessParse.lean`). The snapshot translates those helpers
(fork commit `aa707e2`), and `WitnessContractsProved.lean` proves each
contract from the bodies. `NewEngine` builds its canonical push with
`canonicalDataPushScript` (`CanonicalPush.lean`), not the script builder.

Checked claims:

* `goWitnessProgramInfo_eq`, `goIsScriptHash_eq`, `goIsAnnexed_eq`,
  `goPayToPubKeyHash_eq`, `goCanonicalPush_eq`, `isPushOnly_eq_token`.
* `verifyScript_scriptSig_tooBig`, `verifyScript_scriptPubKey_tooBig`,
  `verifyScript_scriptSig_unparsed`, `verifyScript_scriptPubKey_unparsed`,
  `verifyScript_p2sh_notPushOnly`, `verifyScript_witnessMalleated`.
* `wpIsWitnessProgram`, `wpExtractWitnessProgramInfo`.
* `isScriptHashScriptContract_holds`, `isWitnessProgramScriptContract_holds`,
  `extractWitnessProgramInfoContract_holds`, `isAnnexedWitnessContract_holds`,
  `extractAnnexContract_holds`, `payToPubKeyHashScriptContract_holds`: the
  contracts hold of the translated bodies; `wpExtractWitnessProgramInfoBody`:
  `extractWitnessProgramInfo` computes the rule's `witnessProgram?`;
  `isWitnessPubKeyHashScriptContract_holds`,
  `extractWitnessPubKeyHashContract_holds`,
  `isWitnessTaprootScriptContract_holds`: the sighash code's template tests.
* `wpCanonicalDataPushScript`: for data of 2 to 75 bytes, the canonical push
  is the length byte followed by the data.
* `wpBuildWitnessProgram`: the method computes `buildOutcome`;
  `verifyScript_error_of_buildOutcome`: under WITNESS each of its rejections
  fails the rule; `top_witnessProgram?_eq_finalData`: for a push-only
  scriptSig the witness program read from the stack top is the one read
  from the final push.
* `wpFetchInputPrevOut`: one resolved entry at the index, the rest `nil`.
* `wpSetStack`, `wpEngineSetStack`: the data stack becomes `data.reverse`.
* `wpVerifyTaprootKeySpend`, `keySpendVerdict_eq`: the key-path wrapper
  returns `nil` exactly when the rule's `checkSchnorrSignature` (annex, no
  extension) accepts. `wpVerifyTaprootKeySpend_any`: with a cache that may
  be `nil` and previous outputs that need not be resolved, it returns `nil`
  only when that check accepts (fork commit `713a2a4`).

The whole `NewEngine` and `verifyWitnessProgram` triples are in the sections
below.

Why it matters: these are the decisions that pick which script the engine
runs on a witness spend and on what stack; with them, the engine-level proof
can replace each Go check by the rule's definition.

## The whole `NewEngine` triple

| Module | Content |
| --- | --- |
| `NewEngineFullRule.lean` | `firstScript`, `newEngineContext`, `recordedProgram`, `FetcherAgrees`, `expectedEntries`; the rule-side lemmas. |
| `NewEngineFullFrame.lean` | `WitnessModeRel`, `NewEngineFrame`: the Go values of the returned engine. |
| `NewEngineFull.lean` | `ownWitnessFields_open`, `SigPushOnlyRejects`, **`wpNewEngine_policy`**, `wpNewEngine`. |
| `NewEngineFullAudit.lean` | Axiom audit (`lake build Txscript.Engine.Setup.NewEngineFullAudit`). |

Checked claims:

* `wpNewEngine_policy`: for an index naming input `inp` of a represented
  transaction, `NewEngine` either returns a non-`nil` error, and the Lean
  rule `verifyScript` fails the spend or the SIGPUSHONLY bit rejects a
  scriptSig that is not push-only (`SigPushOnlyRejects`); or returns `nil` and an engine with
  `ownEngine (tokenizerRep GF) (extrasRep GF sc)` in the rule's initial state
  for the first script (`newEngineContext`, `ExecState.initial [] 0`), with
  `NewEngineFrame`: mode fields, a fresh tokenizer, the witness fields of
  `recordedProgram`, the previous-output entries (`expectedEntries`) and the
  hash cache by case. It assumes the callee contracts (tokenizer
  `LittleEndian` specs, `standard.go`/`scriptbuilder.go` contracts,
  `BytesEqualContract`, `ScriptCryptoContracts`,
  `SighashContracts`), the opcode table, a non-`nil` fetcher meeting
  `FetcherSpec` and agreeing with the spent outputs (`FetcherAgrees`), one
  spent output per input, a passed cache built for the spend, `inputAmount`
  the spent amount, a scriptSig shorter than `2 ^ 31` bytes,
  `PolicyOffMinimal` (every policy bit but MINIMALDATA, SIGPUSHONLY and
  DISCOURAGE_UPGRADABLE_NOPS clear; with MINIMALDATA set, both stacks' minimal-data flags are set, and
  `NewEngineFrame` records them as the bit), and the witness bit only with
  the P2SH bit. `wpNewEngine` is its corollary with SIGPUSHONLY clear: an
  error means the rule fails the spend.
* `recordedProgram_rule`, `recordedProgram_eq_rule`, `verifyScript_native`: the
  program the engine records is the one the rule verifies (native: the
  scriptPubKey's, with an empty scriptSig; nested: the stack top the
  push-only scriptSig leaves, of which the scriptSig is the canonical push).
* `scriptCheck_eq_false_of_error`: a failing `verifyScript` fails `scriptCheck`.

Not proved here: `NewEngine` with a `nil` fetcher (the theorem assumes a
non-`nil` fetcher meeting `FetcherSpec`).

## `verifyWitnessProgram`

| Module | Content |
| --- | --- |
| `WitnessProgramOutcome.lean` | `WitnessOutcome`: reject, accept, succeed (taproot context marked to succeed), keep-bottom, run (script, stack, tapscript inputs). |
| `WitnessProgramModel.lean` | `goWitnessOutcome`, the method in Go's order with the DISCOURAGE flags off, and its link to the rule. |
| `WitnessProgramContracts.lean` | `VarIntSerializeSize`, `getStack`; `goVarIntSize_eq`, `goWitnessSize_eq`. |
| `WitnessProgramContractsProved.lean` | The two contracts proved from the translated bodies: `varIntSerializeSizeContract_holds`, `getStackContract_holds`. |
| `WitnessProgramStack.lean` | `GetStack`, `SerializeSize`, `witnessProgramAcceptStack`, `IsPayToAnchorWitnessProgram`; witness-slice ownership. |
| `WitnessProgramTapCtx.lean` | `taprootExecutionCtx` points-to; `newTaprootExecutionCtx`. |
| `WitnessProgramDeps.lean`, `WitnessProgramSpec.lean` | The hypotheses bundle (`WitnessProgramDeps`, `WitnessProgramDeps.ofSnapshot`), the ownership, `witnessPost`, `VerifyWitnessProgramSpec`, `VerifyWitnessProgramSpecWith`, `VerifyWitnessProgramSpecAny`. |
| `WitnessProgramV0.lean`, `WitnessProgramOther.lean`, `WitnessProgramTaproot.lean` | The three case triples. |
| `WitnessProgram.lean` | `wpVerifyWitnessProgram`, `wpVerifyWitnessProgram_any`, `witnessOutcome_rule`. |
| `WitnessProgramAudit.lean` | Axiom audit (`lake build Txscript.Engine.Setup.WitnessProgramAudit`). |

Two callees are stated as contracts and proved from their translated
bodies (`WitnessProgramContractsProved.lean`): `getStack`, whose body
converts `Depth()` to `int` before `make`, on a stack of fewer than
`2 ^ 31` items; and `wire.VarIntSerializeSize`, stated against
`goVarIntSize` and proved equal to the CompactSize length. `WitnessProgramDeps.ofSnapshot` fills the
`isAnnexedWitness`, `extractAnnex` and `payToPubKeyHashScript` fields with
the contracts proved in `WitnessContractsProved.lean`; the leaf-version
constant and comparison are the translated ones.

Checked claims:

* `wpVerifyWitnessProgram`: with the three DISCOURAGE bits the method reads
  clear, a recorded program, a data stack and a witness of fewer than `2 ^ 31`
  items, a witness Go size below `2 ^ 31 - 50`, and the input's own witness at
  an index naming the input, `vm.verifyWitnessProgram(w)` leaves the engine as
  `witnessPost` of `goWitnessOutcome` says: on a run, the script appended to
  `vm.scripts`, the stack set, and for tapscript a taproot context with the
  annex, tapleaf hash, budget `50 + SerializeSize` and `codeSepPos`
  `0xFFFFFFFF`; on the key path, a leaf of the base version `0xc0` with an
  OP_SUCCESSx, or a leaf version without rules (whose script is not scanned
  for OP_SUCCESSx, fork commit `9c971df`), a context marked to succeed. The cases:
  `wpVerifyWitnessProgram_v0`, `_taproot`, `_other`; the Taproot case is a
  corollary of `wpVerifyWitnessProgram_taproot_gen`, stated once for any
  key-path resource on the hash cache and any key-path triple.
* `wpVerifyWitnessProgram_any`: the same with previous-output entries that
  need not be resolved (agreeing with the spent outputs where they are) and,
  on the key path, a hash cache that may be `nil`
  (`VerifyWitnessProgramSpecAny`): the method leaves the engine as
  `witnessPost` of `goWitnessOutcome` says, or returns a non-`nil` error. The
  Taproot case `wpVerifyWitnessProgram_taproot_any` goes through
  `wpVerifyTaprootKeySpend_any`; the version 0 and other cases never read
  the key path's inputs (`verifyWitnessProgramSpecAny_of_spec`).
* `verifyWitnessProgram_of_outcome`, `witnessOutcome_rule`: every outcome is
  the rule's `verifyWitnessProgram`: a rejection fails it, a run is
  `runWitnessScript` (eval, then one true element) under witness v0 or
  tapscript with the annex, the tapleaf hash and the weight
  `witnessSerializedSize witness + 50`, the other outcomes succeed;
  `rejectStack_cases` states the data-stack condition of `rejectStack`.
* `goWitnessSize_eq`: the Go witness size is `witnessSerializedSize`.
* `wpSerializeSize`, `wpWitnessProgramAcceptStack`,
  `wpIsPayToAnchorWitnessProgram`, `wpNewTaprootExecutionCtx`,
  `wpEngineGetStack`.
* `varIntSerializeSizeContract_holds`, `getStackContract_holds`: the
  `wire.VarIntSerializeSize` and `getStack` contracts hold of the translated
  bodies.

The bridge from these field-level points-tos to `ownEngine`/`extrasRep` in the
end-of-script branch of `Step`, with the extras owning `vm.scripts`' capacity,
is `wpWitnessCall` and `witness_join` in
[`../Loop/`](../Loop/README.md) (`ExecWitnessCall.lean`,
`ExecWitnessJoin.lean`). The theorem assumes the DISCOURAGE bits the method
reads are clear, the callee contracts (`getStack` and
`wire.VarIntSerializeSize`, both proved, and the Taproot verification
contracts), and the globals of
`ownWitnessGlobals` (package initialisation).

Why it matters: this is the step that picks the witness script, its stack,
signature version, budget, annex and tapleaf hash; with it, the engine's
witness spends reduce to the rule's `executeWitnessScript`.

## `NewEngine` on flag words it rejects outright

`NewEngineInvalidFlags.lean`. btcd's `NewEngine` returns `ErrInvalidFlags`
when CLEANSTACK is set and both P2SH and WITNESS are clear (before reading
either script); on these words btcd accepts no spend, so it accepts only what
the rule accepts. It also returns an error for a flag word with WITNESS set
and P2SH clear.

Checked claims:

* `wpNewEngine_cleanStack_invalid`: under the caller facts of `wpNewEngine`,
  with CLEANSTACK set and P2SH and WITNESS clear, `NewEngine` returns a
  non-`nil` error. The proof follows `wpNewEngine` to the check (the
  input-index and empty-scripts checks, which also return errors).
* `wpNewEngine_witness_noP2sh_invalid`: under the caller facts of
  `wpNewEngine`, `PolicyOffMinimal`, SIGPUSHONLY and CLEANSTACK clear, with
  WITNESS set and P2SH clear, `NewEngine` returns a non-`nil` error. The proof follows `wpNewEngine`
  through the script checks and the scripts' construction to the check.

Why it matters: these flag words are outside the top-level theorems'
assumptions; this shows btcd accepts nothing under them.
