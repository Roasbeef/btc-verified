# Findings register

Each entry is a proof precondition, an assumption the tools did not supply, or a place where the fork was aligned with a specification (a BIP or Bitcoin Core). An entry records what the proof needs or what the fork now does, how it was found and what was done. Entries keep their number; when the status changes, edit the status line and add the commit. Decisions that follow from a finding live in the [decision register](decisions.md), dated measurements in the [lab notebook](log.md). [Verification ladder](../../wiki/verification-ladder.md) · [Current handoff](../../docs/next.md)

## How these were found

None came from running btcd against btcd. Each surfaced when a Go function had to be given an exact contract and that contract was compared with a definition written independently from the BIP or from Bitcoin Core's source.

1. Fork step 6 moved all spend-path cryptography behind one package, `internal/scriptcrypto`. Each function's doc comment had to state its exact accept and reject conditions, because those comments become the trusted contracts. The fork's tests then compared every wrapper with an independent rendering of the documented conditions, written from the BIP text. Findings 1 and 2 come from that comparison.
2. The Lean contracts for the same functions (`Txscript/Crypto/Contracts.lean`) were each cross-checked three ways: the Go doc comment, the Lean specification, and the btcec source. A contract is a statement that the Go function equals a Lean function, so every place where that statement needs a precondition, or the fork a change to follow the specification, is recorded. Findings 3 to 8 come from that cross-check.
3. The stack proofs (`Txscript/Stack/`) state each method as a list equation for every input. Findings 9 to 11 are the preconditions and tool gaps those equations need.

4. The top-level theorem `newEngine_execute_any` (`Txscript/Engine/Loop/ExecWitnessTop.lean`) has hypotheses that no earlier entry recorded: findings 25 to 29 list the caller facts, size bounds and flag conditions it states; finding 30 records the recorded-program condition it stated until fork commit `9c971df` (`24e83b1` before the fork was rebased).

The fork's port of Core's signature parser (findings 3 to 5) is checked against the Lean transcription of Core's parser (`Secp256k1.Der.parseLax`, written from `pubkey.cpp` v28.0); Core itself was not executed.

## Summary

| # | Finding | Kind | Status |
| --- | --- | --- | --- |
| 1 | Range check on Schnorr `s`, per BIP340 | Specification alignment | In the fork (`ef77b52`) |
| 2 | TapTweak range check, per BIP341 | Specification alignment | On the engine path (`ebe90b4`) and in the exported helpers (`a94a61e`) |
| 3 | Pre-BIP66 signature parsing follows Core's lax parser | Specification alignment | In the fork (`06a0fee`): one port of Core's lax parser for every signature; on the snapshot of `b2f0ec5` the port is proved equal to `Der.parseLax` for every input (`wpParseDERLax`) |
| 4 | Pre-BIP66 sequence length follows Core's lax parser | Specification alignment | With finding 3 (`06a0fee`); proved with it (`wpParseDERLax`) |
| 5 | Strict DER is the BIP66 check in front of the lax parser | Specification alignment | Since `06a0fee`, as in Core |
| 6 | Infinity check on the tweaked key, per BIP341 | Specification alignment | On the engine path (`fa77fb7`) and in the exported helpers (`a94a61e`) |
| 7 | Low-S normalisation | Proof assumption | The fork normalises `s` like Core since `06a0fee`; `wpECDSAVerify` returns `Ecdsa.verifyEncoded false` without the hypothesis, which is removed |
| 8 | Hash and message length preconditions | Precondition | Stated as contract preconditions; the engine always passes 32 bytes |
| 9 | Goose and `int32` slice bounds | Tool gap | Fork uses `int` bounds since `c15308e`; the stack proofs no longer assume `SliceInt32Semantics` |
| 10 | `RotN` wraps in `int32` | Precondition | Bound stated as a hypothesis; the engine calls it with 1 or 2 |
| 11 | `scriptNum.Bytes` panics on the minimum 64-bit integer | Precondition | On `wpBytes` and `wpPushInt`; the numeric handler proofs discharge it from operand bounds |
| 12 | Signature removal follows Core's `FindAndDelete` | Specification alignment | In the fork (`b2f0ec5`): a port of Core's `FindAndDelete`; proved equal to the Lean rule at Go level (`wpFindAndDelete`, `wpRemoveSignature`) |
| 13 | The opcode tables are not in the snapshot | Tool gap | Transcribed and checked for all 256 bytes; table contents are a heap hypothesis |
| 14 | MINIMALIF mode of `popIfBool` | Proof obligation | Handlers proved under `IfModeAgrees`; `dispatchCover_loop` supplies it in the loop state of every spend |
| 15 | Order of the per-opcode checks | Proof obligation | Verdicts agree; proved in `refines_executeOpcode` |
| 16 | `OP_CHECKSIG`: order of signature removal and encoding checks | Proof obligation | Proved in `checkSig_agrees` and the Go-level refinements |
| 17 | `OP_CHECKMULTISIG`: position of the dummy-element check | Proof obligation | Proved in `checkMultiSig_agrees` and the Go-level refinements |
| 18 | BIP143 sighash: the input index must name an input | Precondition | Proved in `wpCalcWitnessSignatureHashRaw` |
| 19 | BIP143 sighash: the script code of a P2WPKH program | Precondition | Stated through `witnessScriptCode` |
| 20 | Legacy sighash: the input index must name an input | Precondition | Assumed by the `calcSignatureHash` triple (`wpCalcSignatureHash`) |
| 21 | Taproot sighash: one spent output per input | Precondition | Assumed by the top-level theorem (finding 25) |
| 22 | Taproot sighash: the hash type fits in a byte | Precondition | Assumed by `wpCalcTaprootSignatureHashRaw` |
| 23 | Taproot hash cache: some input spends a version 1 output | Precondition | Assumed by the Taproot triple through `sigHashesV1`; assumed by the top-level theorem through `SpendKinds` |
| 24 | Witness v0 signature check: the script code is not of P2WPKH shape | Precondition | Assumed by `wpOpcodeCheckSigWitnessV0` and the witness v0 refinement theorems; derived in the loop proof (`not_p2wpkhShape_of_reaches`) |
| 25 | Previous outputs resolved for witness spends | Precondition | Assumed by `newEngine_execute_any` (`FetcherAgrees`, `hres`) |
| 26 | The hash cache passed to `NewEngine` is built for the spend | Precondition | Assumed by `wpNewEngine` and `newEngine_execute_any` (`ownHashCache`) |
| 27 | `inputAmount` equals the spent amount | Precondition | Assumed by `wpNewEngine` and `newEngine_execute_any` (`hamount`) |
| 28 | Size bounds on the scriptSig, the input index and the witness | Precondition | Assumed by `newEngine_execute_any` (`hsiglen`, `SpendKinds`) |
| 29 | Flag conditions: policy flags off; witness bit only with the P2SH bit | Precondition | Assumed by `wpNewEngine` and `newEngine_execute_any` (`PolicyOff`, `hwb`) |
| 30 | The top stack element is checked before the witness program, per BIP 141 | Specification alignment | In the fork (`9c971df`; `24e83b1` before the rebase); `newEngine_execute_any` no longer assumes anything of a recorded program that reads as false |
| 31 | `TaprootOutputKey`: the merkle root is shorter than `2^63 - 32` bytes | Precondition | On `TaprootOutputKeyContract`; `wpVerifyTaprootLeafCommitmentFields` discharges it with the 32-byte root |
| 32 | The taproot output-key contracts no longer say a key-parse error differs from the two tweak errors | Specification narrowing | `TaprootOutputKeyContract` and `TaprootOutputKeyFromTweakContract` state only `err ≠ nil` when the key does not lift; the one caller uses only the lifted case |
| 33 | The curve assumptions of the Schnorr proofs are reduced to the cofactor fact | Assumption narrowing | Closed (2026-12-02): `SchnorrFacts` is the theorem `schnorrFacts`, from `Point.smul_groupOrder_of_onCurve`; the Go proofs assume no curve fact (issue 21) |
| 34 | The secp256k1/v4 the fork builds against is a patched dcrd | Fork change | Roasbeef/dcrd `secp256k1-goose` (`8d142b5d`, four commits on v4.4.1), replaced in every go.mod of the btcd fork; equivalence with upstream by differential tests, the patched functions on the verify path proved from their bodies |
| 35 | `inverseCandidate` (the `math/big` helper of the scalar inverse) returns and has no visible effects | Trusted helper | `InverseCandidateContract` in `SecpArith`: some 32 bytes, argument given back; replaces the functional `ScalarInverseValNonConstContract` |
| 36 | Tapscript Schnorr failures: the fork's error codes do not split as Core's | Error-name mismatch | Verdicts agree (`SigLink.schnorr` compares `isOk`); error names are not compared; `parseTaprootSigAndPubKey_zero_hashType` proves one case |

## 1 · Range check on Schnorr `s`, per BIP340

BIP340 verification fails if `s >= n`, and so does the Lean rule (`Schnorr.verify`, steps 2–3). Since `ef77b52` the fork makes that range check itself inside the boundary, in `SchnorrSignatureParse` through `ScalarBelowOrder`, whichever btcec version is linked. The contract states the same check (`schnorrSigParses`), and the fork's tests check that `s = n - 1` passes and `s >= n` fails. Moving to btcec v2.5.1 is blocked by an unrelated vet failure ([issue #9](https://github.com/Roasbeef/btclean/issues/9)). [Decision D14](decisions.md#d14--align-the-fork-with-the-bips-where-the-library-differs) · [Lean rule](../../BtcLean/Crypto/Secp256k1/Schnorr.lean)

## 2 · TapTweak range check, per BIP341

BIP341 says to fail if the tweak `t = TapTweak(P || root)` is at or above the group order. Since `ebe90b4` the engine path fails the Taproot commitment in that case (`ErrTapTweakOutOfRange`). The exported helpers `ComputeTaprootOutputKey`, `ComputeTaprootKeyNoScript`, `TweakTaprootPrivKey`, `VerifyTaprootLeafCommitment` and `TapscriptProof.ToControlBlock` are off the engine path. Since `a94a61e` they follow BIP341 too: each has an error-returning `…Checked` variant that in-tree callers use, and the old functions return nil in the failure case and are deprecated. [Lean rule](../../BtcLean/Script/Taproot/Tweak.lean)

## 3 · Pre-BIP66 signature parsing follows Core's lax parser

Bitcoin Core parses every ECDSA signature with `ecdsa_signature_parse_der_lax`, and the Lean rule uses its transcription `Der.parseLax`, which accepts long-form length encodings. Without the DERSIG flag, that is for blocks before BIP66 activated, this parser alone decides which encodings are read. Since `06a0fee` the fork parses every ECDSA signature with `parseDERLax`, a clause-by-clause Go port of Core's parser that Goose translates with its body, so pre-BIP66 parsing in the fork is Core's. The strict path keeps the engine's BIP66 check in front of the same parser, as Core does. The fork matches the 6,735-spend verdict corpus, and a 300,000-input differential test compares the port with a second rendering of Core's C code. The trusted ECDSA leaf shrank to `ECDSAVerifyRS(pubKey, hash, r, s)` with `r` and `s` already range-checked. On the snapshot of `b2f0ec5` the port is proved equal to `Der.parseLax` for every input (`wpParseDERLax`). [Proof](Txscript/Crypto/LaxDer.lean) · [Lean parser](../../BtcLean/Crypto/Secp256k1/Der.lean)

## 4 · Pre-BIP66 sequence length follows Core's lax parser

Core's lax parser ignores the sequence length and any bytes after `s`. The fork's `parseDERLax` does the same since `06a0fee`, as part of finding 3, and is proved with it (`wpParseDERLax`).

## 5 · Strict DER is the BIP66 check in front of the lax parser

Under the DERSIG flag, BIP66 (`Der.isStrict`) decides which encodings are accepted. Since `06a0fee` the fork's strict path is the engine's own signature-encoding check followed by `parseDERLax`, as in Core, so the proofs need no separate strict parser related to `Der.isStrict`.

## 6 · Infinity check on the tweaked key, per BIP341

If `P + t·G` is the point at infinity, BIP341 and Core fail. Since `fa77fb7` the fork's `taprootOutputKeyFromTweak` returns `ErrTapTweakInfinity` there, tested with a constructed key (`d` known, `t = n - d`). Since `a94a61e` the exported helpers of finding 2 make the same check. The contracts state the error, and the nil-error outcome is exactly the Lean `tweakPubKey` succeeding (`tweakOutcome_iff_tweakPubKey`). [Contracts](Txscript/Crypto/Contracts.lean)

## 7 · Low-S normalisation

Core normalises `s` to the low half before verifying, so the Lean rule's `Ecdsa.verifyEncoded` does too. Relating a verifier that takes `s` as given to the rule needs verification to be invariant under `s ↦ n - s`, which follows from the curve group law. The group law is not yet proved for the Lean curve specification, so the ECDSA triples took `VerifyNegSInvariant` as a named hypothesis. Since `06a0fee` the fork normalises `s` itself (`normalizeS`, proved in `wpNormalizeS`) before the trusted leaf, as Core does, so `wpECDSAVerify` returns `Ecdsa.verifyEncoded false` without that hypothesis, which is removed. [Proof](Txscript/Crypto/NormalizeS.lean) · [Issue #5](https://github.com/Roasbeef/btclean/issues/5)

## 8 · Length preconditions on hashes and messages

For an ECDSA hash that is not 32 bytes, the library uses the first `min(len, 32)` bytes where the Lean rule rejects. For Schnorr, Go requires a 32-byte message where `Schnorr.verify` accepts any length. The engine only ever passes 32-byte digests, so both are preconditions of the contracts.

## 9 · Goose and `int32` slice bounds

`stack.nipN` sliced with `int32` bounds (`s.stk[:sz-1]`). Goose converts an index expression to `int` but not slice bounds, and Perennial's slice rule only steps on 64-bit bounds, so the translated code could not step in the model. This is a gap in the tools, not a difference in behaviour. The stack proofs carried the missing rule as the typeclass hypothesis `SliceInt32Semantics`. Since fork commit `c15308e` the bounds in `nipN`, `PeekByteArray`, the tokenizer and the opcode-removal helpers are `int`, and the hypothesis has been dropped: the stack proofs on that snapshot no longer assume it. The upstream fix belongs in Goose. [Stack proofs](Txscript/Stack/)

## 10 · `RotN` wraps in `int32`

`entry := 3*n - 1` wraps for `n` between 1,431,655,766 and 2^31 - 1, giving a small positive index, so Go rotates a short stack and returns nil where the list rule fails. The engine calls `RotN` only with 1 and 2. `wpRotN` assumes `3n ≤ 2^31`, which `OP_ROT` and `OP_2ROT` meet. The operation-count and stack-size bounds the handlers and signature covers need are derived in the loop proof: `StepInv.initial`, `StepInv.step` and `StepInv.run` keep the count at most 201 and the stack at most `2 ^ 30 - 4` elements (at most 1,000 after every successful step), `dispatch_bound` states what one rule step may change, and `codeSepInScript_of_count`, `multiSigPre_of_count` and `tapBudgetFits_of_count` give the covers' state preconditions. The corresponding `2n - 1` in `SwapN` and `OverN` also wraps, but to a negative value on which Go errors, as the rule does; `sint_two_mul_sub_one` proves that. [Proof](Txscript/Stack/Loops.lean)

## 11 · `scriptNum.Bytes` panics on the minimum 64-bit integer

For `n = -2^63`, negation overflows, the loop does not run, and the code indexes an empty slice. `ScriptNum.encode` is total. `wpBytes` and `wpPushInt` assume `n ≠ -2^63`. Each arithmetic handler proof discharges that from its operand bounds: operands are at most four bytes, so results fit in five. [Proof](Txscript/Stack/Push.lean)

## 12 · Signature removal follows Core's `FindAndDelete`

Before a legacy signature check, Core removes every occurrence of the pushed signature from the script code with `FindAndDelete`; the Lean rule does the same (`Script.findAndDelete code (pushEncoding sig)`). Since `b2f0ec5` the fork removes signatures with `findAndDelete` and `pushEncoding`, a port of Core's functions that Goose translates with bodies, so they can be proved equal to the Lean `findAndDelete` outright. That proof is written: `wpFindAndDelete` shows the translated `findAndDelete` returns the Lean `findAndDelete` of the script and pattern, and `wpRemoveSignature` shows `removeSignature` returns it for `pushEncoding sig`, with `wpPushEncoding` and `wpScriptOpEnd` under them. They assume `BytesEqualContract` and a signature shorter than `2 ^ 63 - 5` bytes. The fork matches the 6,735-spend verdict corpus, and a 300,000-case differential test compares the port with a second rendering of Core's C++.

The related `OP_CODESEPARATOR` removal, `removeOpcodeRaw`, agrees with Core's script-code serialisation on every script that tokenizes; the engine executes only such scripts. That is now derived inside the loop proof: `CodeInv.initial` and `CodeInv.step` show the remaining bytes and the script code are whole-token suffixes of a tokenizing script, `tokenize_of_reaches`, `tokenize_findAndDelete` and `pushEncoding_token` show signature removal keeps them tokenizing, and `removalFits_of_tokenize` and `legacyCodeFits_of` give the signature handlers' precondition (`Engine/Loop/README.md`). Where signature removal sits relative to the other checks is the subject of findings 16 and 17. Found while stating the triple for the earlier signature-removal function, `removeOpcodeByData`. [Lean rule](../../BtcLean/Script/Interpreter/FindAndDelete.lean) · [Tokenizer proofs](Txscript/Tokenizer/)

## 13 · The opcode tables are not in the snapshot

Goose's package initialiser is dropped because it needs a model of `bufio`, so `opcodeArray`, `opcodeArrayRef` and `successOpcodes` are global names without contents in the snapshot. The tokenizer proofs transcribe both tables from `opcode.go`, check all 256 entries against the Lean rule by kernel evaluation (`opcodeLength_cases`, `opcodeLength_token`, `successOpcodeTable_eq`), and assume as a heap hypothesis (`isOpcodeTable`, `isSuccessTable`) that the globals hold those tables. The engine-level proof must discharge that hypothesis from package initialisation, or the tables must be made compile-time constants in the fork. The same applies to `groupOrder`, `halfOrder` and the tag strings the boundary proofs assume are initialised. The top-level theorem assumes the tables through `Setup.ownWitnessGlobals`; the reason there is no program to prove them against is in [`Txscript/Init/`](Txscript/Init/README.md). [Tables](Txscript/Tokenizer/Table.lean)

## 14 · MINIMALIF mode of `popIfBool`

`popIfBool` decides whether `OP_IF` requires a minimal argument from the engine's witness version and Taproot context; the Lean rule decides it from the signature version of the script being run. The conditional handlers are proved under `IfModeAgrees`, which says btcd's test agrees with the rule's signature version. It holds in Tapscript, in every legacy script without a witness program, and in version 0 scripts with the MINIMALIF policy flag off. `dispatchCover_loop` (`Engine/Loop/ExecWitnessMid.lean`) supplies `IfModeAgrees` in the loop state of every spend, and `Tame` (`ExecWitnessTame.lean`) confines the scripts before a witness script to pushes, small numbers, `OP_HASH160` and `OP_EQUAL`. The remaining scripts never execute `OP_IF`: in a version 1 spend, the scriptSig, the scriptPubKey and a P2SH redeem script, which there are empty, push-only or the witness-program template; and, with the policy flag on, the scripts of a version 0 spend other than the witness script, which concerns policy only. Found while stating the triple for `popIfBool`. [Handlers](Txscript/Engine/If.lean)

## 15 · Order of the per-opcode checks

btcd's `executeOpcode` checks, in order: disabled opcode, `OP_VERIF` and `OP_VERNOTIF`, then the opcode count or else the push size, then whether the branch is skipped. The rule checks push size, opcode count, then disabled. Both check the stack size after a successful step. The verdict is the same, since each check that fails in one fails in the other; which error is reported can differ only when two checks fail on the same opcode. btcd skips the push-size check for counted opcodes, which carry no data. Some handlers likewise report an error class other than the rule's. The handler template therefore asks only that an error on one side is an error on the other. Showing the orders agree at verdict level is `refines_executeOpcode` (`Engine/Loop/Execute.lean`), through `dispatch_of_disabled`, `dispatch_of_verIf`, `dispatch_of_enabled`, `countOpcode_of_counted`, `countOpcode_of_uncounted` and `runOpcode_of_skipped`. [Handler template](Txscript/Engine/Handler.lean)

## 16 · `OP_CHECKSIG`: order of signature removal and encoding checks

In Core's `OP_CHECKSIG` for base scripts, `FindAndDelete` runs first, for every signature including an empty one, followed by the check that the script code was not changed (a policy flag, CONST_SCRIPTCODE), and only then the signature and public-key encoding checks (`interpreter.cpp` v28.0, lines 320 to 343). btcd orders these steps differently: it handles an empty signature first, and for a non-empty one removes the signature inside the verifier, after the encoding checks and parsing, and applies the constant-script-code check after verification. The fork keeps btcd's order. The proof of `opcodeCheckSig` against the rule must show that the two orders give the same verdict under consensus flags, using that no signature hash is computed on the paths where the order matters; under policy flags only the error reported may differ. Found when the fork's signature removal was compared with Core call site by call site (fork commit `b2f0ec5`). Not executed against Core. The orders are shown to give the same verdict by `checkSig_agrees` (`Engine/Sig/`), and the Go handlers are proved to return the models in the legacy, witness v0 and tapscript modes.

## 17 · `OP_CHECKMULTISIG`: position of the dummy-element check

btcd checks the extra stack element that `OP_CHECKMULTISIG` consumes (it must be empty under the NULLDUMMY flag, BIP147) before it removes the signatures from the script code and before any signature is verified; Core checks it after the verification loop. The fork keeps btcd's order. The proof of `opcodeCheckMultiSig` must show the orders agree at verdict level: with the element non-empty under the flag both fail the script, with it empty both take the same path, and only the error reported may differ. Found in the same comparison as finding 16. Not executed against Core. The orders are shown to agree at verdict level by `checkMultiSig_agrees` (`Engine/Sig/`), and the Go handlers are proved to return the models in all three modes.

## 18 · BIP143 sighash: the input index must name an input

`calcWitnessSignatureHashRaw` returns an error for an index past the last input, and its triple assumes the index is not negative; the Lean `witnessV0` is total and returns the constant `one` there. This is a precondition of the triple, not a difference in the rule: the engine passes its own input index, which the top-level theorem assumes names an input (finding 28). Proved in `wpCalcWitnessSignatureHashRaw`. [Triple](Txscript/Sighash/WitnessV0.lean)

## 19 · BIP143 sighash: the script code of a P2WPKH program

The Go function accepts either the 22-byte P2WPKH program or its 25-byte P2PKH script code and hashes the latter in both cases; the Lean `witnessV0` takes the script code as given. The triple states the Go behaviour through `witnessScriptCode`, which is the identity on every script code the engine passes. [Triple](Txscript/Sighash/WitnessV0.lean)

## 20 · Legacy sighash: the input index must name an input

The Lean `legacy` is total and returns `one` for an index past the last input. The triple for `calcSignatureHash`, `wpCalcSignatureHash`, assumes a non-negative index that names an input; the engine passes its own input index. The triple also assumes the script code tokenizes and is shorter than `2 ^ 31` bytes; the loop proof derives those two from the running script (`removalFits_of_tokenize`, `legacyCodeFits_of_count`, `CodeInv.step`). The index is a caller fact of the top-level theorem (finding 28). [Triple](Txscript/Sighash/LegacyHash.lean)

## 21 · Taproot sighash: one spent output per input

The Lean `taproot` returns `none` unless the list of spent outputs has one entry per input. The Go function does not check the length; it relies on the prevout fetcher supplying every entry. The triples take `ownPrevOuts` with a list of that length as a precondition, which the engine-setup proof must establish. Read from the Go source; not machine-checked. [Predicates](Txscript/Sighash/Repr.lean)

## 22 · Taproot sighash: the hash type fits in a byte

The Go function `calcTaprootSignatureHashRaw` takes a 32-bit hash type and checks it, returning an error for a value that is not valid; the Lean `Sighash.taproot` takes a byte. `wpCalcTaprootSignatureHashRaw` assumes the hash type is below 256 and compares the Go function with the rule on `UInt8.ofNat hashType`. The engine reads the hash type from one signature byte, so the engine-level proof must supply the bound. [Triple](Txscript/Sighash/TaprootSighash.lean)

## 23 · Taproot hash cache: some input spends a version 1 output

`newTxSigHashes` stores the BIP341 spent-output sub-hashes only if some input counts as version 1, that is, if its previous output is a pay-to-taproot program. The Taproot triple reads those fields through `sigHashesV1`, and `ownTxSigHashes_sigHashesV1` gives that predicate when some input counts as version 1, so the Taproot triple assumes that some input spends a version 1 output. The engine-setup proof must establish it for each Taproot spend. [Cache](Txscript/Sighash/NewTxSigHashes.lean)

## 24 · Witness v0 signature check: the script code is not of P2WPKH shape

BIP143 specifies the script code for a pay-to-witness-pubkey-hash program as the pay-to-pubkey-hash script of its key hash. `calcWitnessSignatureHashRaw` applies that rule inside the hash function (finding 19), while the engine runs the pay-to-pubkey-hash script directly and passes it as the script code. `wpOpcodeCheckSigWitnessV0`, `refines_opcodeCheckSig_witnessV0` and `refines_opcodeCheckSigVerify_witnessV0` assume the script code is not of pay-to-witness-pubkey-hash shape (`isP2WPKHProgram … = false`, in `WitnessV0SigPre`), so the hash commits to it as given. The engine-level proof derives the shape condition for each witness v0 spend: `not_p2wpkhShape_of_reaches` shows that from the P2WPKH program shape only `OP_0` and `OP_DATA_20` are reached, and `witnessV0SigPre_of_count` and `multiSigWitnessV0Pre_of_count` (`Engine/Loop/SigCodePre.lean`) give `WitnessV0SigPre` and `MultiSigWitnessV0Pre`. [Handler](Txscript/Engine/Sig/Go/RefinesCheckSigWitnessV0.lean)

## 25 · Previous outputs resolved for witness spends

The theorem `newEngine_execute_any` assumes, for a spend whose engine records a witness program, that the previous outputs the Go code reads are the spent outputs of the represented spend. It takes a non-`nil` fetcher meeting `FetcherSpec` (a `FetchPrevOutput` that returns `nil` when `lookup op = none` and otherwise a pointer to a represented output with `lookup op = some out`); one spent output per input (`hspent`); and `FetcherAgrees`: wherever the fetcher resolves input `i`'s previous outpoint, it returns `spent[i]`. With a recorded program it also assumes `(hashCache ≠ null ∨ AllResolve lookup tx) ∧ (lookup inp.prevout).isSome`: the hash cache is passed, or every previous output resolves through the fetcher, and the signed input's previous output resolves. `ready_of_frame` derives from these that the engine's hash cache is not `nil` and the signed input's entry holds its spent output. This is the engine-setup form of findings 21 and 23. [Theorem](Txscript/Engine/Loop/ExecWitnessTop.lean) · [Setup](Txscript/Engine/Setup/README.md)

## 26 · The hash cache passed to `NewEngine` is built for the spend

`NewEngine` takes a caller-supplied hash cache and uses it as given. `wpNewEngine` and `newEngine_execute_any` assume `Sig.ownHashCache hashCache tx spent`: the cache is `nil`, or it is a cache built for the represented transaction and spent outputs (`ownTxSigHashes`). When the cache is `nil` and a program is recorded, `NewEngine` builds one with `newTxSigHashes` (`NewEngineFrame.cacheBuilt`), which needs every previous output to resolve (finding 25). [Theorem](Txscript/Engine/Loop/ExecWitnessTop.lean) · [Cache](Txscript/Sighash/NewTxSigHashes.lean)

## 27 · `inputAmount` equals the spent amount

`NewEngine` takes the amount of the signed input as an argument and the BIP143 signature check hashes it. `wpNewEngine` and `newEngine_execute_any` assume `amount` is the spent amount of the represented spend (`hamount`, the `SpendContext.amount` of the input at the index). [Theorem](Txscript/Engine/Loop/ExecWitnessTop.lean)

## 28 · Size bounds on the scriptSig, the input index and the witness

`newEngine_execute_any` assumes one size fact, `TxFits tx`: the transaction's serialization with its witnesses (the rule's `Codec.encode`) is at most 4,000,000 bytes, `wire.MaxBlockPayload`. From it the engine's bounds are proved (`SizeFits.lean`): a scriptSig shorter than `2 ^ 31` bytes and a witness whose Go size plus 50 is below `2 ^ 30` (with `Setup.goWitnessSize` the transcription of `TxWitness.SerializeSize`, equal to the length of the witness's encoding, `encode_witness_length`). The index bound `2 ^ 63` holds of every signed index (`toNat_sint_lt`). Until this change the three bounds were separate hypotheses (`hsiglen`, `SpendKinds.index`, `SpendKinds.size`). The index is also assumed not negative and to name input `inp` (`hpos`, `hinp`; proved for the node's work items, `Blockchain/`). `wpVerifyWitnessProgram` assumes the witness has fewer than `2 ^ 31` items, which the size bound gives. [Theorem](Txscript/Engine/Loop/ExecWitnessTop.lean) · [Size bound](Txscript/Engine/Loop/SizeFits.lean) · [Witness program](Txscript/Engine/Setup/README.md)

## 29 · Flag conditions: policy flags off; witness bit only with the P2SH bit

The Lean rule models every policy flag as off. `wpNewEngine` and `newEngine_execute_any` assume `PolicyOff flags`: the fourteen policy bits of the flag word are clear (`Engine/Flags.lean`), MINIMALDATA, CONST_SCRIPTCODE, MINIMALIF, the discourage bits and CLEANSTACK among them. They also assume `hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true`: the witness bit is set only together with the P2SH bit. The handler, dispatch and `executeOpcode` layers have accept-only forms with MINIMALDATA on (`Engine/README.md`); the loop and the top-level theorems are not stated for them. [Flags](Txscript/Engine/Flags.lean) · [Theorem](Txscript/Engine/Loop/ExecWitnessTop.lean)

## 30 · The top stack element is checked before the witness program, per BIP 141

The engine records a witness program `(v, p)` when the flags, the scriptSig, the scriptPubKey and the presence of a witness select one (`Setup.recordedProgram`). BIP 141, Bitcoin Core's `VerifyScript` and the Lean rule's `verifyScript` require, after the script that leaves the program (the scriptPubKey of a native program, the redeem script of a nested one), a non-empty stack whose top element is true, and only then verify the witness program. The proof of the engine order against the rule needed this check at that point; up to fork commit `713a2a4` the top-level theorem therefore assumed it of the recorded program: `castToBool p = true` for an unwrapped 32-byte version 1 program under the TAPROOT flag (`hprog`), and, for a version 0 program reading as false, that the SHA-256 and the HASH160 of the witness's last element read as true (`hcommit`).

Since fork commit `9c971df` (`24e83b1` before the fork was rebased), `Step` calls `CheckErrorCondition(false)` before `verifyWitnessProgram`, as it already did after the scriptPubKey of a P2SH spend: an empty stack fails with `ErrEmptyStack` and a false top with `ErrEvalFalse`. The check pops the program; every outcome of `verifyWitnessProgram` then replaces the stack, marks a taproot context to succeed, or reads only the version push, which is true for every version those outcomes handle. The loop proof steps through the check (`wpCheckErrorCondition` now also gives the popped stack) and `witness_join` takes the call on the version push (`outcome_ne_rejectStack`, `done_accept`, `done_keepBottom`). `hprog`, `hcommit`, `StageRel.falseProg`, `okB_verifyWitnessProgram_v0`, `run_payToWitnessKeyHashScript_error` and `done_accept_top` are removed. The fork's verdict corpus is unchanged, and `TestWitnessProgramTopChecked` covers programs that read as false and as true. [Theorem](Txscript/Engine/Loop/ExecWitnessTop.lean) · [Step](Txscript/Engine/Loop/ExecWitnessStep.lean) · [Engine order](Txscript/Engine/Loop/ExecModel.lean)

## 31 · `TaprootOutputKey`: the merkle root is shorter than `2^63 - 32` bytes

`TapTweakHash(internalKey, merkleRoot)` makes a slice with capacity `len(internalKey) + len(merkleRoot)`. Perennial's `make` needs that 64-bit sum to be a non-negative `int`, which the slices' lengths alone do not give (each is below `2^63`, the sum may not be). `wpTapTweakHash` therefore assumes `len(internalKey) + len(merkleRoot) < 2^63`, and `TaprootOutputKeyContract` assumes `len(merkleRoot) + 32 < 2^63`: `TaprootOutputKey` calls `TapTweakHash` only after the key has parsed, so the key is 32 bytes there. In Go the sum cannot overflow, since no process holds slices of `2^63` bytes. The one caller, `wpVerifyTaprootLeafCommitmentFields`, passes the merkle root it computed, 32 bytes (`merkleRootOfPath_length_of_length`). [Contract](Txscript/Crypto/Contracts.lean) · [Caller](Txscript/Taproot/Commitment.lean)

## 32 · The taproot output-key contracts no longer say a key-parse error differs from the two tweak errors

Until the two taproot output-key leaves were proved, `TaprootOutputKeyContract` and `TaprootOutputKeyFromTweakContract` were assumed, and on a key that `parseXOnly` rejects they promised an error that is not nil and is neither `ErrTapTweakOutOfRange` nor `ErrTapTweakInfinity`. The proof from the bodies (`wpTaprootOutputKeyFromTweak`, `wpTaprootOutputKey`) gives only `err ≠ nil` there: the error comes from btcec's `schnorr.ParsePubKey`, a `fmt.Errorf` pointer or a `secp256k1.Error` value, and neither `ErrorfContract` nor `ParsePubKeyContract` says where those are allocated, so nothing distinguishes them from the two `errors.New` pointers. Both contracts now state `err ≠ interface.nil` in that case. Nothing used the stronger form: the one caller, `wpVerifyTaprootLeafCommitmentFields`, calls `TaprootOutputKey` only on a key it has already lifted. [Contracts](Txscript/Crypto/Contracts.lean) · [Proof](Txscript/Crypto/Secp/Taproot.lean)

## 33 · The curve assumptions of the Schnorr proofs are reduced to the cofactor fact

`SecpEcdsaHyps` no longer has a field `curve : CurveFacts`: `curveFacts` proves it from `BtcLean.Secp256k1.Point.add_onCurve`, and `SecpEcdsaHyps.curve` is that theorem. `SchnorrFacts` had two fields, `p` prime and `((n - e) mod n)⋅P = -(e⋅P)` for every point on the curve; it now has one, `smul_order : ∀ P, P.OnCurve → Point.smul groupOrder P = Point.infinity`. Primality is `fieldPrime_prime` (`SchnorrFacts.prime`), and the negation identity follows from `smul_order` by `Point.smul_groupOrder_sub` (`SchnorrFacts.smul_neg`). `smul_order` is the cofactor-1 fact (the curve has exactly `n` points), which `BtcLean` did not prove when this finding was written; it was tracked in [issue 21](https://github.com/Roasbeef/btclean/issues/21). [Facts](Txscript/Crypto/Secp/SchnorrArith.lean) · [Group law](Txscript/Crypto/Secp/Math.lean)

Update, 2026-12-02: the cofactor fact is proved. `BtcLean.Secp256k1.natCard_point` shows that mathlib's point group of `y² = x³ + 7` over `ZMod p` has exactly `n` elements, without Hasse's bound: the group has at most `2p + 1` points, `n` divides its order because `G` has order `n`, `2p + 1 < 3n`, and the order is not `2n` because no point has order 2 (`-7` is not a cube modulo `p`, checked by one modular power). `Point.smul_groupOrder_of_onCurve` reads `n⋅P = O` back for every point on the curve, `schnorrFacts` proves `SchnorrFacts` from it, and `SecpSchnorrHyps` no longer has the field `facts`: `SecpSchnorrHyps.facts` is that theorem. The Go proofs now assume no fact about the curve. [Cofactor](../../BtcLean/Crypto/Secp256k1/Cofactor.lean)

## 34 · The secp256k1/v4 the fork builds against is a patched dcrd

Every module of the btcd fork that requires `github.com/decred/dcrd/dcrec/secp256k1/v4` replaces it with `github.com/roasbeef/dcrd/dcrec/secp256k1/v4` at `v4.0.0-20261202093919-8d142b5d6f72`: branch `secp256k1-goose` of the Roasbeef/dcrd fork, v4.4.1 plus four commits, each made so that Goose translates the signature verify path. (1) `FieldVal.Set` and `ModNScalar.Set` copy through a local (`v := *val; *f = v`) instead of `*f = *val`, a struct copy between two memory places that Goose's model check rejects. (2) `jacobianG` and `ecdsa.orderAsFieldVal` are set by the named functions `makeJacobianG` and `makeOrderAsFieldVal` from the constant bytes of `Gx`, `Gy` and `n`, in place of called function literals over the `math/big` curve parameters. (3, 4) `ModNScalar.InverseValNonConst` takes a candidate inverse from `inverseCandidate` (`math/big.Int.ModInverse`, as upstream computes it), keeps it only when one scalar multiplication shows `w·a = 1`, and otherwise computes `a^(n-2)` with `inverseFermat`, so the result never depends on `math/big` being right; zero gives zero as before.

Equivalence with upstream is by test, not proof: `goose_equiv_test.go` compares each changed function with the code it replaces (the original `Set` struct copy on random unnormalized limbs and on aliased arguments; the original `math/big` inverse limb for limb on edge values, values at or above `n`, 100,000 random scalars, the Fermat fallback alone on 2,000 more, and `inverseValChecked` fed wrong candidates; the initialisers against the `math/big`-derived values), and the dcrd, btcec, txscript (with the 6,735-spend verdict corpus) and blockchain tests pass against the patched package. What is proved is the patched code's behaviour from its translated bodies: `wpFieldSet`, `wpScalarSet` and the `NewPublicKey` wrappers ([Copy.lean](Txscript/Crypto/Secp/Copy.lean)) and `wpInverseValNonConst` ([ScalarInverse.lean](Txscript/Crypto/Secp/ScalarInverse.lean)). `makeJacobianG` and `makeOrderAsFieldVal` are translated but not proved, and the package variables they initialise stay package state. With the checked inverse, ECDSA verification measured about 5% slower than upstream, inside that run's ±16% spread (benchmarks in `log.md`, 2026-12-02); the Fermat-only version it replaces was about 70% slower.

## 35 · `inverseCandidate` returns and has no visible effects

`ModNScalar.InverseValNonConst` in the patched dcrd calls `inverseCandidate(&valBytes)`, which computes a candidate inverse with `math/big`. `math/big` has no Lean model here, so `generate_secp.py` leaves the helper untranslated, and `SecpArith` assumes `InverseCandidateContract`: given read access to a 32-byte array, it returns some 32-byte array and gives the argument back. Nothing is assumed about the returned bytes: `inverseValChecked` reduces them to a scalar, keeps it only when its product with the input is one (then it is the inverse, by uniqueness of inverses modulo the prime `n`), and otherwise computes the inverse with `inverseFermat`, both proved. This replaces the former functional assumption `ScalarInverseValNonConstContract` (the method returns `a^(n-2) mod n`), which is now a theorem (`wpInverseValNonConst`). What remains trusted is that the helper returns, does not panic, and writes no memory the caller can see; in Go it allocates only fresh `big.Int` values. [Contract](Txscript/Crypto/Secp/Arith.lean) · [Proof](Txscript/Crypto/Secp/ScalarInverse.lean)

## 36 · Tapscript Schnorr failures: the fork's error codes do not split as Core's

The Lean rule now names a failed tapscript Schnorr check with Core's code: `CheckSchnorrSignature` (`interpreter.cpp:1673-1698`, v28.0) reports `SCRIPT_ERR_SCHNORR_SIG_SIZE` for a signature that is neither 64 nor 65 bytes, `SCRIPT_ERR_SCHNORR_SIG_HASHTYPE` for a 65-byte signature with hash type `0x00` or a hash type with no BIP341 message, and `SCRIPT_ERR_SCHNORR_SIG` when verification fails, in that order; the interpreter passes the code on (`SignatureChecker.checkSchnorr`, `SpendContext.signatureChecker_checkSchnorr`). The fork's `opcodeCheckSig` and `opcodeCheckSigAdd` group the same failures differently, as the Go-order models transcribe them (`Engine/Sig/Verifier.lean`, `Engine/Sig/CheckSig.lean`):

| Failure | Core v28.0 | Fork |
| --- | --- | --- |
| 32-byte key that does not lift | the size or hash-type code if the signature has one, else `SCHNORR_SIG` | the `SchnorrPubKeyParse` error, before the signature is looked at |
| length other than 64 or 65 | `SCHNORR_SIG_SIZE` | `ErrInvalidTaprootSigLen` |
| 65 bytes, hash type `0x00` | `SCHNORR_SIG_HASHTYPE` | `ErrInvalidTaprootSigLen` |
| body that `SchnorrSignatureParse` rejects (`r ≥ p` or `s ≥ n`) | `SCHNORR_SIG_HASHTYPE` if the hash type has no BIP341 message, else `SCHNORR_SIG` | the `SchnorrSignatureParse` error, before the hash type is looked at |
| hash type with no BIP341 message | `SCHNORR_SIG_HASHTYPE` | `ErrNullFail` (the sighash error is an invalid signature) |
| verification fails | `SCHNORR_SIG` | `ErrNullFail` |

The verdicts agree in every row: each is a failure on both sides. The refinement is therefore stated at the verdict: the Schnorr clause of `SigLink` compares `(checker.checkSchnorr sig pubKey pos).isOk` with the fork's call sequence, and `checkSig_agrees` and `checkSigAdd_agrees` say that both fail or both succeed with the same state (`Agrees`), not which error each returns. `parseTaprootSigAndPubKey_zero_hashType` proves the third row's fork side; `checkSchnorrSignature_zero_hashType` proves the Lean rule's side. The other rows are read off the models, which transcribe the Go source; no theorem states them. Consensus is unaffected; a test or a caller that compares error codes with Core would see the difference. Nothing was changed in the fork. [Link](Txscript/Engine/Sig/Link.lean) · [Models](Txscript/Engine/Sig/Verifier.lean)
