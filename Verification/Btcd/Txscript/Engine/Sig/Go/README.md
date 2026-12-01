# Signature opcodes: the Go triples

Perennial triples for the fork's signature-opcode code (`opcode.go`,
`sigvalidate.go`, `engine.go`, commit `b2f0ec5`), against the Go-order models
of `Engine/Sig/`, and their composition with the verdict theorems into
handler refinements.

| Module | Content |
| --- | --- |
| `Basic.lean` | `ScriptErrRel`, `SigErrRel`: Go errors against `SigError` outcomes; slice and word lemmas. |
| `Encoding.lean`, `SigEncoding.lean` | `checkHashTypeEncoding`, `checkPubKeyEncoding`, `isCompressedPubKey`, `checkSignatureEncoding`. |
| `Helpers.lean` | `subScript`, `tallysigOp`, the `[:len-1]` subslice. |
| `ParseBase.lean`, `NewBase.lean` | `parseBaseSigAndPubkey`, `parseBaseSigVerifier`, `newBaseSigVerifier`, `newBaseSegwitSigVerifier`. |
| `Struct.lean` | `proofgen`-style struct instances for `sigVerifier`, `baseSigVerifier`, `taprootSigVerifier`, `sigCheck`, `verifyResult`. |
| `Deps.lean` | `SigDeps`: the other workers' code, as hypotheses. |
| `VerifyBase.lean` | `verifySigCheck` (ECDSA), `checkSignature`, `baseSigVerifier.verifySig`, `baseSigVerifier.Verify`, `sigVerifier.Verify` (kind base). |
| `CheckSigLegacy.lean` | `opcodeCheckSig` in a legacy script returns `Sig.checkSig`. |
| `RefinesCheckSig.lean` | `SigHandlerRefines`; `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` in legacy scripts. |
| `DepsProved.lean` | `SigDeps.removeSignature` and `SigDeps.calcSignatureHash` from their proved triples (`RemoveSignatureSpec`, `CalcSignatureHashSpec`). |
| `VerifySegwitV0.lean` | `baseSigVerifier.verifySegwitV0`, `sigVerifier.Verify` (kind witness v0); `ownHashCache`. |
| `CheckSigWitnessV0.lean` | `opcodeCheckSig` in a witness v0 script returns `Sig.checkSig`. |
| `HashCacheRep.lean` | `HashCacheRep`: the extras hold the hash cache `vm.hashCache`. |
| `RefinesCheckSigWitnessV0.lean` | `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` in witness v0 scripts. |
| `Audit.lean` | Axiom audit. |

Checked claims:

* `wpCheckHashTypeEncoding`, `wpCheckPubKeyEncoding`, `wpCheckSignatureEncoding`:
  each check returns its transcription's outcome (`ScriptErrRel`).
* `wpSubScript`, `wpTallysigOp`.
* `wpParseBaseSigAndPubkey`, `wpNewBaseSigVerifier`, `wpNewBaseSegwitSigVerifier`:
  the constructors return the transcription's outcome (`SigErrRel`,
  `BaseRep`) for any `SigOps` whose parse fields are the contracts'.
* `wpVerifyBase`: `Verify` of a legacy verifier is ECDSA over the legacy
  sighash of the script code with the signature removed, with the removal
  flag (`baseResult`).
* `wpOpcodeCheckSigLegacy`: with no witness program and no taproot context,
  for any flag word, `opcodeCheckSig` returns nil exactly when the Go-order
  model succeeds, with its stack.
* `refines_opcodeCheckSig_legacy`, `refines_opcodeCheckSigVerify_legacy`:
  `SigHandlerRefines` (the template plus the precondition `LegacySigPre`:
  `CodeSepInScript` and `LegacyCodeFits`, stack elements of at most `0xffff`
  bytes and a script code from `lastCodeSep` on that is shorter than
  `2 ^ 31` bytes and tokenizes) on `0xac` and `0xad` under `LegacySigCover`
  (no taproot context, no witness program, `PolicyOff`, the running script is
  the context's, `scriptIdx ≥ 0`), given `SigDeps`, `ScriptCryptoContracts`
  and a `SigRep` of the extras. `LegacyCodeFits.removal`: it gives
  `RemovalFits` (`removalFits_of_tokenize`) for the signature, which
  `wpOpcodeCheckSigLegacy` and `wpVerifyBase` take.
* `wpRemoveSignatureRO`, `wpCalcSignatureHashRO`: the statements of the
  `SigDeps` fields `removeSignature` and `calcSignatureHash`
  (`RemoveSignatureSpec`, `CalcSignatureHashSpec`), proved from
  `wpRemoveSignature` and `wpCalcSignatureHash`. They assume what those
  triples assume: `BytesEqualContract` and a signature shorter than
  `2 ^ 63 - 5` bytes; the `SighashContracts`, the `LittleEndian` specs, the
  opcode table and the `LittleEndian` variable, and a script code that
  tokenizes to its end with fewer than `2 ^ 31` bytes. The two fields
  carry the size and tokenization conditions; `removeSignatureSpec_of` and
  `calcSignatureHashSpec_of` discharge them from `BytesEqualContract`, the
  sighash contracts and the opcode table and `LittleEndian` variable as
  persistent facts, which `ExecHyps` derives from its globals.
  (shorter than `2 ^ 63 - 5` bytes; the code after removal tokenizes and is
  shorter than `2 ^ 31` bytes).
* `wpVerifySegwitV0`, `wpVerifyWitnessV0`: `Verify` of a witness v0 verifier
  is ECDSA over the BIP143 sighash of `witnessScriptCode` of the script code
  at the engine's input amount (`segwitResult`),
  whether `vm.hashCache` is set (`ownHashCache`) or built by
  `newTxSigHashes`; assumes some input counts as version 0 and, with no cache,
  entries that build it (`BuildsCache`; `buildsCache_of_allPrevOuts` for fully
  resolved ones).
* `wpOpcodeCheckSigWitnessV0`: with a version 0 witness program and no
  taproot context, for any flag word, `opcodeCheckSig` returns nil exactly
  when the Go-order model succeeds, with its stack; assumes the script code
  is not a P2WPKH program.
* `wpOpcodeCheckSigWitnessV0_any`: the same without the resolution of the
  previous outputs: with no hash cache and a previous output `newTxSigHashes`
  reads unresolved, the handler returns the script error `ErrMissingPrevOut`
  (code `82` at fork commit `9c971df`; added in `713a2a4`) and otherwise the Go-order model's
  outcome; `wpOpcodeCheckSigWitnessV0` is its corollary.
* `refines_opcodeCheckSig_witnessV0`, `refines_opcodeCheckSigVerify_witnessV0`:
  `SigHandlerRefines` on `0xac` and `0xad` under `WitnessV0SigCover` (no
  taproot context, a version 0 program, `scriptIdx` the witness script's,
  `PolicyOff`, the running script the context's, some input counting as
  version 0, and every previous-output entry resolved when `vm.hashCache` is
  `nil`) and `WitnessV0SigPre` (`CodeSepInScript`, and the script code is
  not a P2WPKH program), given `SigDeps`, `ScriptCryptoContracts`,
  `SighashContracts`, a `SigRep` and a `HashCacheRep`.

`SigDeps` (all hypotheses, no axioms): the values of `errECDSAParse` (non-nil),
`binary.LittleEndian` and `errSigHashInputIndex` and the package variables'
read-only points-to facts; `removeSignature` (= Lean `removeSignature`, for a
signature shorter than `2 ^ 63 - 5` bytes);
`calcSignatureHash` (= `Sighash.legacy`, for a script code that tokenizes
with fewer than `2 ^ 31` bytes); `checkSignature` returns the
Boolean `verifySigCheck` returns (cache transparency); `errors.As` on a script `Error`
(true) and on `errECDSAParse` (false). `DepsProved.lean` proves the
`removeSignature` and `calcSignatureHash` statements, so only the signature
cache's method remains a hypothesis of the top-level theorems.
The `errors.As` and `checkSignature` fields are fields of `SigDeps` that
`StdErrorsAs.lean` and `StdCheckSignature.lean` prove the statements of
(below): the no-match case needs `errECDSAParse` to be an `errors.New` value,
which is a fact of package initialisation, and `checkSignature` needs the
signature cache's method contract. `SigDepsResidual`
([`../../../Init/SigDepsResidual.lean`](../../../Init/SigDepsResidual.lean))
keeps only the fields with no proof and builds `SigDeps` from them.

The tapscript signature opcodes and `OP_CHECKMULTISIG(VERIFY)` are covered in
the sections below.

Why it matters: these are the first signature handlers whose Go source is
proved to give the Lean rule's verdict, closing the opcode-handler layer of the
engine refinement for legacy and witness v0 `OP_CHECKSIG(VERIFY)`, on which
the fork-choice stack's script validation rests.

## Tapscript signature opcodes

| Module | Content |
| --- | --- |
| `TapscriptParse.lean`, `TapscriptNew.lean` | `parseTaprootSigAndPubKey`, `newTaprootSigVerifier`, `newBaseTapscriptSigVerifier` (`TapRep`, `TapOutcome`). |
| `TapscriptDeps.lean`, `TapscriptRep.lean` | `TapSigDeps`: the Taproot sighash's package variables; `TapSigRep`: the hash cache the extras hold. |
| `TapscriptVerify.lean` | Schnorr `verifySigCheck`/`checkSignature`, `taprootSigVerifier.verifySig`, `sigVerifier.verifyTapscript` with its option closures, `sigVerifier.Verify` (kinds 3 and 4). |
| `TapscriptCheckSig.lean`, `TapscriptRefines.lean` | `opcodeCheckSig` in a tapscript returns `Sig.checkSig`; `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` in tapscripts. |
| `CheckSigAddTapscript.lean`, `CheckSigAddRefines.lean` | `opcodeCheckSigAdd` returns `Sig.checkSigAdd`; `OP_CHECKSIGADD` with and without a taproot context. |
| `TapscriptAudit.lean` | Axiom audit of the tapscript modules. |

Checked claims:

* `wpParseTaprootSigAndPubKey`, `wpNewTaprootSigVerifier`, `wpNewBaseTapscriptSigVerifier`: the constructors return their transcriptions' outcomes for any `SigOps` whose Schnorr parse fields are the contracts'.
* `wpVerifyTapscript`, `wpVerifyTapscriptKind`: `Verify` of a tapscript verifier is BIP340 verification over the Lean `Sighash.taproot` with the annex and the BIP342 extension (`tapscriptResult`), assuming the cache holds the BIP341 sub-hashes (`sigHashesV1`) and `prevOuts` holds the signed input's spent output; `wpVerifyUnknownKey`.
* `wpOpcodeCheckSigTapscript`, `wpOpcodeCheckSigAdd`: with a taproot context the handlers return the Go-order models, data stack and budget included (`TapModelPost`), assuming a budget of at least `-2 ^ 31 + 50`.
* `refines_opcodeCheckSig_tapscript`, `refines_opcodeCheckSigVerify_tapscript`, `refines_opcodeCheckSigAdd`: `SigHandlerRefines` on `0xac`, `0xad`, `0xba` under `TapSigCover` / `CheckSigAddCover` (each including the signed input's previous-output entry resolved to its spent output and a hash cache that is not `nil`) and `TapBudgetFits`, given `SigDeps`, `TapSigDeps`, the contracts, a `SigRep` and a `TapSigRep`; `refines_opcodeCheckSigAdd_noTaproot`: `HandlerRefines` on `0xba` with no taproot context.

`TapSigDeps` (hypotheses): the values of `errInvalidTaprootSigHashType`, `errSigHashSingleNoOutput` and `chainhash.TagTapSighash` (and the tag's bytes) with their read-only points-to facts, and these two errors and `errSigHashInputIndex` non-nil. `TapSigRep` (hypotheses, with a taproot context): when the hash cache is not `nil`, the extras hold the cache `newTxSigHashes` builds for the represented transaction and spent outputs (`ownTxSigHashes`), and they record that some input of the represented spend spends a version 1 output (`hasV1Inputs`). `OP_CHECKSIGADD` is proved with MINIMALDATA off.

`wpVerifyTapscript_any`, `wpVerifyTapscriptKind_any`,
`wpOpcodeCheckSigTapscript_any`, `wpOpcodeCheckSigAdd_any` (and
`wpOpcodeCheckSigAdd_minimal_any` below) drop the cache and resolution
preconditions: the cache may be `nil` and `prevOuts` need not hold the
signed input's spent output. They hold for a `SigOps` whose tapscript sighash
is the Lean one where `TapReady` holds for the hash type and undefined where
it fails; that is where the fork's sighash returns `ErrMissingPrevOut` (fork
commit `713a2a4`), the verifier reports an invalid signature, and the
handler a non-nil error. The theorems without `_any` are their corollaries.

Why it matters: these close the opcode-handler layer of the engine refinement for the tapscript signature opcodes, on which Taproot script-path validation rests.

## Multisig opcodes in legacy scripts

| Module | Content |
| --- | --- |
| `MultiSigStruct.lean` | proofgen-style struct instances for `parsedSigInfo`. |
| `MultiSigOwn.lean` | `ownKeys`, `ownInfos`: the key slots and signature infos of `opcodeCheckMultiSig`. |
| `MultiSigLegacy.lean` | `opcodeCheckMultiSig` in a legacy script returns `Sig.checkMultiSig` (`MultiSigPost`). |
| `MultiSigShape.lean` | A successful `checkMultiSig` run pushes a Boolean and changes only the stack and operation count. |
| `MultiSigRefines.lean` | `MultiSigPre`; `OP_CHECKMULTISIG`, `OP_CHECKMULTISIGVERIFY` in legacy scripts. |
| `MultiSigAudit.lean` | Axiom audit of the `MultiSig*` modules. |

Checked claims:

* `wpOpcodeCheckMultiSigLegacy`: with no witness program and no taproot context, under `PolicyOff`, `opcodeCheckMultiSig` returns nil exactly when the Go-order model succeeds, with its data stack and operation count. The proof has one loop invariant per Go loop; the key walk's invariant is that running `multiSigLoop` from the current state gives the walk's result.
* `checkMultiSig_ok_shape`: a successful model run outside tapscript pushes a Boolean onto a stack at least three items shorter and adds to the operation count.
* `refines_opcodeCheckMultiSig_legacy`, `refines_opcodeCheckMultiSigVerify_legacy`: `SigHandlerRefines` on `0xae` and `0xaf` under `LegacySigCover`, with the precondition `MultiSigPre` (`CodeSepInScript` and an operation count below `2 ^ 62`), given `SigDeps`, `ScriptCryptoContracts` and a `SigRep`.

Why it matters: with these, `OP_CHECKSIG(VERIFY)` and `OP_CHECKMULTISIG(VERIFY)` are proved from Go source to the Lean rule for legacy scripts.

## Multisig opcodes in witness v0 scripts and tapscripts

| Module | Content |
| --- | --- |
| `MultiSigWitnessV0.lean` | `witnessV0Env`; `opcodeCheckMultiSig` in a witness v0 script returns `Sig.checkMultiSig` (`MultiSigPost`), or `ErrMissingPrevOut` with unresolved previous outputs and no cache. |
| `MultiSigWitnessV0Refines.lean` | `MultiSigWitnessV0Pre`; `OP_CHECKMULTISIG`, `OP_CHECKMULTISIGVERIFY` in witness v0 scripts. |
| `MultiSigTapscript.lean` | `OP_CHECKMULTISIG`, `OP_CHECKMULTISIGVERIFY` with a taproot context. |

Checked claims:

* `wpOpcodeCheckMultiSigWitnessV0_any`: with a version 0 witness program and no taproot context, for any flag word, `opcodeCheckMultiSig` returns nil exactly when the Go-order model succeeds, with its data stack and operation count, except that with no hash cache and a previous output `newTxSigHashes` reads unresolved it may return the script error `ErrMissingPrevOut` (code `82`). The proof follows the legacy one with the same loop invariants; the signature-removal loop is skipped, and in each round that reaches the sighash the two hash cache branches (`vm.hashCache`, or `newTxSigHashes`, `wpNewTxSigHashes_entries`) are joined on either `ownTxSigHashes` before `calcWitnessSignatureHashRaw` or the return of `ErrMissingPrevOut` from inside the key walk, which leaves through the handler's postcondition. It assumes, besides the legacy triple's hypotheses, a hash cache that is `nil` or built for the represented transaction and spent outputs, with no cache previous-output entries one per input agreeing with the spent outputs where resolved, some input counting as version 0, and a script code that is not a P2WPKH program.
* `wpOpcodeCheckMultiSigWitnessV0`: its corollary for fully resolved previous outputs when the cache is `nil`: the Go-order model's outcome.
* `witnessV0Env_facts`: in a witness v0 frame the witness v0 `SigEnv` agrees with the rule's signature version and MINIMALDATA is clear.
* `refines_opcodeCheckMultiSig_witnessV0`, `refines_opcodeCheckMultiSigVerify_witnessV0`: `SigHandlerRefines` on `0xae` and `0xaf` under `WitnessV0SigCover`, with the precondition `MultiSigWitnessV0Pre` (`WitnessV0SigPre` and an operation count below `2 ^ 62`), given `SigDeps`, `ScriptCryptoContracts`, `SighashContracts`, a `SigRep` and a `HashCacheRep`.
* `wpOpcodeCheckMultiSig_tapscript`, `refines_opcodeCheckMultiSig_tapscript`, `refines_opcodeCheckMultiSigVerify_tapscript`: with a taproot context the Go handlers return a non-nil error (`ErrTapscriptCheckMultisig`) and the rule fails (BIP342 disables both opcodes); `HandlerRefines` on `0xae` and `0xaf` with no hypotheses beyond the cover.

Why it matters: with these, `OP_CHECKMULTISIG(VERIFY)` is proved from Go source to the Lean rule in all three script modes: legacy, witness v0 and tapscript.

## Standard-library facts: `errors.As` and `checkSignature`

| Module | Content |
| --- | --- |
| `StdErrorsAsWalk.lean` | `errors.As`: the first-match and leaf cases, from the standard library's body. |
| `StdErrorsAs.lean` | `errors.As` on a script `Error` and on an `errors.New` value; the statements of `SigDeps.errorsAsScript` and `errorsAsEcdsa`. |
| `StdCheckSignature.lean` | `checkSignature` with and without a signature cache. |
| `StdAudit.lean` | Axiom audit. |

The signature handlers call `errors.As(err, &scriptErr)` with a target of type
`*txscript.Error`, on a script `Error` value or on `errECDSAParse`
(`var errECDSAParse = errors.New(...)`). Perennial translates `errors.As` from
its Go model of `errors`: `As` calls the tree walk `asWalk`, which calls
`asAssign` and then looks for `As` and `Unwrap` methods. Perennial's
`errors.As.spec` and its proofs are not built here, so `StdErrorsAsWalk.lean`
re-proves the two cases the handlers need, following them: the error is
assignable to the target type at once, or it is a leaf error that is not. The
function bodies are reached through `FuncUnfold` instances; these bodies read
no package state, so the triples do not ask for `isPkgInit errors`.
`txscript.Error` is a named struct type with an `Error() string` method, so it
is a valid target, and `*errors.errorString`, the dynamic type of an
`errors.New` value, has only the method `Error`, so it is a leaf error and not
assignable.

`checkSignature(sigCache, c)` (`sigvalidate.go`) calls `verifySigCheck(c)` when
`sigCache` is `nil`, and otherwise the method `(*SigCache).checkSignature(c)`.
The method is declared in `sigcache.go`, which the snapshot does not translate
(only the `SigCache` type is declared), so its behaviour is a hypothesis,
`SigCacheMethodContract`: on a non-nil cache the method returns what
`verifySigCheck(c)` returns. The fork's comment on the method states why this
is expected: entries are added only after a successful verification, keyed on
the exact sighash, signature and public key bytes. The statements are about
calls whose result is a Go `bool`, as is the `SigDeps.checkSignature` field,
so `wpCheckSignature_of_cache` is that field's statement.

Checked claims:

* `typeSetContains_method`, `asTypeTyped_of_not_assignable`: Perennial's two
  helper lemmas, re-proved.
* `wpAsAssign`: `asAssign` returns `asAssignable T ii`, storing the error when
  it is assignable and leaving the target unchanged otherwise.
* `wpAsWalk_match`, `wpAs_match`: on an error assignable to `T`, `asWalk` and
  `As` return `true` with the error stored.
* `wpAsWalk_leaf`, `wpAs_leaf`: on a leaf error not assignable to `T`, they
  return `false` with the target unchanged.
* `underlying_error_ty`, `isInterfaceType_error_ty`, `identByName_error_ty`,
  `asTarget_error_ty`: `txscript.Error`'s underlying type is its struct type,
  not an interface, it is identified by name, and it is a valid `errors.As`
  target.
* `isLeafError_errorString`, `errorString_ne_error_ty`,
  `asAssignable_errorString`, `asDecided_errorString`: an `errors.New` value is
  a leaf error, not assignable to `txscript.Error`, and the model decides
  that.
* `wpErrorsAsScript`: `errors.As` on a script `Error` value with a
  `*txscript.Error` target returns `true` (the statement of
  `SigDeps.errorsAsScript`).
* `wpErrorsAsErrorString`, `wpErrorsAsEcdsa`: on an `errors.New` value it
  returns `false` and leaves the target unchanged (the statement of
  `SigDeps.errorsAsEcdsa` for an `ecdsaErr` that is such a value).
* `wpCheckSignature_nil`: with a `nil` cache, `checkSignature` refines
  `verifySigCheck` for every postcondition on the Boolean result.
* `wpCheckSignature_of_cache`: given `SigCacheMethodContract`, the same for
  every cache pointer.

Not proved here: that `errECDSAParse` holds an `errors.New` value (package
initialisation) and the behaviour of the signature cache's method; both are
fields of `SigDepsResidual`, which the top-level theorem takes in place of
`SigDeps`.

Why it matters: the statements about `errors.As` and the cache-free path of
`checkSignature` no longer rest on assumed standard-library behaviour; only
the package-state and cache facts do.

## MINIMALDATA on: the accept-only signature handlers

| Module | Content |
| --- | --- |
| `SigHandlerMinimal.lean` | `SigHandlerRefinesStrict`: `SigHandlerRefines` with the accept-only post `HandlerPostStrict`. |
| `LegacySigCoverMinimal.lean`, `WitnessV0SigCoverMinimal.lean`, `CheckSigAddCoverMinimal.lean` | The covers with `PolicyOffMinimal` in place of `PolicyOff`, and without the resolution of the previous outputs or a hash cache. |
| `MultiSigLegacyMinimal.lean`, `MultiSigWitnessV0Minimal.lean`, `CheckSigAddTapscriptMinimal.lean` | The handler triples with MINIMALDATA free. |
| `MultiSigRefinesMinimal.lean`, `MultiSigWitnessV0RefinesMinimal.lean`, `CheckSigAddRefinesMinimal.lean` | The accept-only refinements. |
| `RefinesCheckSigLegacyMinimal.lean`, `RefinesCheckSigWitnessV0Minimal.lean`, `TapscriptRefinesMinimal.lean` | `OP_CHECKSIG(VERIFY)` under the covers with `PolicyOffMinimal` (all accept-only); `TapSigCoverMinimal`. |
| `TapscriptAny.lean` | `tapOpsAny`: the sighash restricted to `TapReady`; `tapModelPost_of_restrict`, `ownHashCache_sigHashesV1`. |
| `MinimalAudit.lean` | Axiom audit. |

Checked claims:

* `SigHandlerRefines.strict`, `HandlerRefinesStrict.toSig`: a
  `SigHandlerRefines` theorem gives `SigHandlerRefinesStrict` under the same
  cover and precondition, and a `HandlerRefinesStrict` theorem is one under
  any state precondition.
* `LegacySigCover.toMinimal`, `WitnessV0SigCover.toMinimal`,
  `CheckSigAddCover.toMinimal`: each original cover implies the one without
  the MINIMALDATA bit.
* `wpOpcodeCheckMultiSigLegacy_minimal`,
  `wpOpcodeCheckMultiSigWitnessV0_minimal`, `wpOpcodeCheckSigAdd_minimal`: the
  handlers return the Go-order models for any flag word and either
  value of the data stack's minimal flag
  (`wpOpcodeCheckMultiSigWitnessV0_minimal` is a corollary of
  `wpOpcodeCheckMultiSigWitnessV0_any`).
* `refines_opcodeCheckMultiSig_legacy_minimal` (`0xae`),
  `refines_opcodeCheckMultiSigVerify_legacy_minimal` (`0xaf`): accept-only
  under `LegacySigCoverMinimal` and `MultiSigPre`;
  `refines_opcodeCheckMultiSig_witnessV0_minimal`,
  `refines_opcodeCheckMultiSigVerify_witnessV0_minimal`: accept-only under
  `WitnessV0SigCoverMinimal` and `MultiSigWitnessV0Pre`;
  `refines_opcodeCheckSigAdd_minimal` (`0xba`): accept-only under
  `CheckSigAddCoverMinimal` and `TapBudgetFits`, and
  `refines_opcodeCheckSigAdd_strict` under `CheckSigAddCover`.

* `TapSigCover.toMinimal`: the tapscript cover implies `TapSigCoverMinimal`.
* `refines_opcodeCheckSig_legacy_minimal`,
  `refines_opcodeCheckSigVerify_legacy_minimal`: `SigHandlerRefinesStrict`
  on `0xac` and `0xad` under `LegacySigCoverMinimal`, with the
  preconditions and hypotheses of the `PolicyOff` theorems.
* `refines_opcodeCheckSig_witnessV0_minimal`,
  `refines_opcodeCheckSigVerify_witnessV0_minimal`,
  `refines_opcodeCheckSig_tapscript_minimal`,
  `refines_opcodeCheckSigVerify_tapscript_minimal`:
  `SigHandlerRefinesStrict` on `0xac` and `0xad` under
  `WitnessV0SigCoverMinimal` and `TapSigCoverMinimal`, which ask neither for
  the previous outputs to resolve nor for a hash cache, from the `_any`
  triples (`wpOpcodeCheckSigWitnessV0_any`, `wpOpcodeCheckSigTapscript_any`
  with `tapOpsAny` and `checkSig_restrictTap`); the multisig and
  `OP_CHECKSIGADD` refinements above likewise come from
  `wpOpcodeCheckMultiSigWitnessV0_any` and `wpOpcodeCheckSigAdd_minimal_any`.
* `tapRestricts_tapOpsAny`, `tapModelPost_of_restrict`,
  `ownHashCache_sigHashesV1` (`TapscriptAny.lean`): `tapOpsAny` restricts the
  sighash of `SigOps.ofSpend`; `TapModelPost` of a restricted model is that
  of the full one or a non-`nil` error; a cache that is `nil` or built for a
  spend with a version 1 input is `nil` or holds the BIP341 sub-hashes. These handlers pop byte arrays
  and never read the MINIMALDATA bit; `wpOpcodeCheckSigLegacy`,
  `wpOpcodeCheckSigWitnessV0`,
  `wpOpcodeCheckSigTapscript` and the model theorem `checkSig_agrees` now
  hold for any flag word: they follow each policy bit's test and return its
  error, as the models do, and the minimal refinements compare the models
  with the rule through `Sig.checkSig_agrees_any` and its multisig and
  `OP_CHECKSIGADD` forms (`../PolicyClear.lean`), so every signature
  handler is accept-only with the policy bits free; the legacy
  `OP_CHECKSIG(VERIFY)` refinements under `LegacySigCoverMinimal` are now
  accept-only too.

With these, every byte of the dispatch switch has a theorem with the
MINIMALDATA bit free. The model-level comparison with the rule is in
[`../README.md`](../README.md).
