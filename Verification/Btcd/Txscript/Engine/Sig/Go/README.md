# Signature opcodes: the Go triples

Perennial triples for the fork's signature-opcode code (`opcode.go`,
`sigvalidate.go`, `engine.go`, commit `bfb9708`), against the Go-order models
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
| `DepsProved.lean` | `SigDeps.removeSignature` and `SigDeps.calcSignatureHash` statements from their proved triples; legacy `Verify` from them. |
| `CheckSigLegacyProved.lean`, `RefinesCheckSigLegacyProved.lean` | The legacy handler and its refinements with those two triples; `RemovalFits`, `LegacyProvedPre`. |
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
  under `PolicyOff`, `opcodeCheckSig` returns nil exactly when the Go-order
  model succeeds, with its stack.
* `refines_opcodeCheckSig_legacy`, `refines_opcodeCheckSigVerify_legacy`:
  `SigHandlerRefines` (the template plus the precondition `CodeSepInScript`)
  on `0xac` and `0xad` under `LegacySigCover` (no taproot context, no witness
  program, `PolicyOff`, the running script is the context's, `scriptIdx ≥ 0`),
  given `SigDeps`, `ScriptCryptoContracts` and a `SigRep` of the extras.
* `wpRemoveSignatureRO`, `wpCalcSignatureHashRO`: the statements of the
  `SigDeps` fields `removeSignature` and `calcSignatureHash`, proved from
  `wpRemoveSignature` and `wpCalcSignatureHash`. They assume what those
  triples assume: `BytesEqualContract` and a signature shorter than
  `2 ^ 63 - 5` bytes; the `SighashContracts`, the `LittleEndian` specs, the
  opcode table and the `LittleEndian` variable, and a script code that
  tokenizes to its end with fewer than `2 ^ 31` bytes.
* `wpBaseVerifyProved`, `wpVerifyBaseProved`: `Verify` of a legacy verifier
  with those two triples in place of the fields, assuming the script code after
  signature removal tokenizes and is shorter than `2 ^ 31` bytes.
* `wpOpcodeCheckSigLegacyProved`, `refines_opcodeCheckSig_legacyProved`,
  `refines_opcodeCheckSigVerify_legacyProved`: the legacy handler triple and
  refinements with `removeSignature` and `calcSignatureHash` from their
  triples. They add the byte-equality, sighash and `LittleEndian` contracts,
  the opcode table (`⊢ isOpcodeTable tbl`), and the state precondition
  `LegacyProvedPre`: `CodeSepInScript`, and a non-empty signature second on
  the stack satisfies `RemovalFits` with the script code from `lastCodeSep` on
  (shorter than `2 ^ 63 - 5` bytes; the code after removal tokenizes and is
  shorter than `2 ^ 31` bytes).
* `wpVerifySegwitV0`, `wpVerifyWitnessV0`: `Verify` of a witness v0 verifier
  is ECDSA over the BIP143 sighash of `witnessScriptCode` of the script code
  at the engine's input amount, with match flag `false` (`segwitResult`),
  whether `vm.hashCache` is set (`ownHashCache`) or built by
  `newTxSigHashes`; assumes some input counts as version 0.
* `wpOpcodeCheckSigWitnessV0`: with a version 0 witness program and no
  taproot context, under `PolicyOff`, `opcodeCheckSig` returns nil exactly
  when the Go-order model succeeds, with its stack; assumes the script code
  is not a P2WPKH program.
* `refines_opcodeCheckSig_witnessV0`, `refines_opcodeCheckSigVerify_witnessV0`:
  `SigHandlerRefines` on `0xac` and `0xad` under `WitnessV0SigCover` (no
  taproot context, a version 0 program, `scriptIdx` the witness script's,
  `PolicyOff`, the running script the context's, some input counting as
  version 0, and every previous-output entry resolved when `vm.hashCache` is
  `nil`) and `WitnessV0SigPre` (`CodeSepInScript`, and the script code is
  not a P2WPKH program), given `SigDeps`, `ScriptCryptoContracts`,
  `SighashContracts`, `HashEqualsSemantics`, a `SigRep` and a `HashCacheRep`.

`SigDeps` (all hypotheses, no axioms): the values of `errECDSAParse` (non-nil),
`binary.LittleEndian` and `errSigHashInputIndex` and the package variables'
read-only points-to facts; `removeSignature` (= Lean `removeSignature`);
`calcSignatureHash` (= `Sighash.legacy`); `checkSignature` behaves as
`verifySigCheck` (cache transparency); `errors.As` on a script `Error`
(true) and on `errECDSAParse` (false). `DepsProved.lean` proves the
`removeSignature` and `calcSignatureHash` statements under the preconditions
of their triples, and the `…legacyProved` theorems use those in place of the
fields.
The `errors.As` fields stay hypotheses: Perennial's `errors.As.spec` needs
the `errors` package initialized and, for the no-match case, the value of
`errECDSAParse` as a known `errors.New` error.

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
* `refines_opcodeCheckSig_tapscript`, `refines_opcodeCheckSigVerify_tapscript`, `refines_opcodeCheckSigAdd`: `SigHandlerRefines` on `0xac`, `0xad`, `0xba` under `TapSigCover` / `CheckSigAddCover` (each including the signed input's previous-output entry resolved to its spent output) and `TapBudgetFits`, given `SigDeps`, `TapSigDeps`, the contracts, a `SigRep` and a `TapSigRep`; `refines_opcodeCheckSigAdd_noTaproot`: `HandlerRefines` on `0xba` with no taproot context.

`TapSigDeps` (hypotheses): the values of `errInvalidTaprootSigHashType`, `errSigHashSingleNoOutput` and `chainhash.TagTapSighash` (and the tag's bytes) with their read-only points-to facts, and these two errors and `errSigHashInputIndex` non-nil. `TapSigRep` (hypotheses, with a taproot context): the extras hold the cache `newTxSigHashes` builds for the represented transaction and spent outputs (`ownTxSigHashes`), and they record that some input of the represented spend spends a version 1 output (`hasV1Inputs`). `OP_CHECKSIGADD` is proved with MINIMALDATA off.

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
| `MultiSigWitnessV0.lean` | `witnessV0Env`; `opcodeCheckMultiSig` in a witness v0 script returns `Sig.checkMultiSig` (`MultiSigPost`). |
| `MultiSigWitnessV0Refines.lean` | `MultiSigWitnessV0Pre`; `OP_CHECKMULTISIG`, `OP_CHECKMULTISIGVERIFY` in witness v0 scripts. |
| `MultiSigTapscript.lean` | `OP_CHECKMULTISIG`, `OP_CHECKMULTISIGVERIFY` with a taproot context. |

Checked claims:

* `wpOpcodeCheckMultiSigWitnessV0`: with a version 0 witness program and no taproot context, under `PolicyOff`, `opcodeCheckMultiSig` returns nil exactly when the Go-order model succeeds, with its data stack and operation count. The proof follows the legacy one with the same loop invariants; the signature-removal loop is skipped, and in each round that reaches the sighash the two hash cache branches (`vm.hashCache`, or `newTxSigHashes`) are joined on `ownTxSigHashes` before `calcWitnessSignatureHashRaw`. It assumes, besides the legacy triple's hypotheses, a hash cache that is `nil` or built for the represented transaction and spent outputs, some input counting as version 0, and a script code that is not a P2WPKH program.
* `witnessV0Env_facts`: in a witness v0 frame the witness v0 `SigEnv` agrees with the rule's signature version and MINIMALDATA is clear.
* `refines_opcodeCheckMultiSig_witnessV0`, `refines_opcodeCheckMultiSigVerify_witnessV0`: `SigHandlerRefines` on `0xae` and `0xaf` under `WitnessV0SigCover`, with the precondition `MultiSigWitnessV0Pre` (`WitnessV0SigPre` and an operation count below `2 ^ 62`), given `SigDeps`, `ScriptCryptoContracts`, `SighashContracts`, `HashEqualsSemantics`, a `SigRep` and a `HashCacheRep`.
* `wpOpcodeCheckMultiSig_tapscript`, `refines_opcodeCheckMultiSig_tapscript`, `refines_opcodeCheckMultiSigVerify_tapscript`: with a taproot context the Go handlers return a non-nil error (`ErrTapscriptCheckMultisig`) and the rule fails (BIP342 disables both opcodes); `HandlerRefines` on `0xae` and `0xaf` with no hypotheses beyond the cover.

Why it matters: with these, `OP_CHECKMULTISIG(VERIFY)` is proved from Go source to the Lean rule in all three script modes: legacy, witness v0 and tapscript.
