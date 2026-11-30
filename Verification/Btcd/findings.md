# Findings register

Each entry is a place where btcd's Go code, the Lean spend rule, a BIP or Bitcoin Core disagree, or where a proof needed an assumption the tools did not supply. An entry records the input, what each side does, whether a spend can reach it, how it was found and what was done. Entries keep their number; when the status changes, edit the status line and add the commit. Decisions that follow from a finding live in the [decision register](decisions.md), dated measurements in the [lab notebook](log.md). [Verification ladder](../../wiki/verification-ladder.md) · [Current handoff](../../docs/next.md)

## How these were found

None came from running btcd against btcd. Each surfaced when a Go function had to be given an exact contract and that contract was compared with a definition written independently from the BIP or from Bitcoin Core's source.

1. Fork step 6 moved all spend-path cryptography behind one package, `internal/scriptcrypto`. Each function's doc comment had to state its exact accept and reject conditions, because those comments become the trusted contracts. The fork's tests then compared every wrapper with an independent rendering of the documented conditions, written from the BIP text. Findings 1 and 2 are where that rendering and btcec disagreed.
2. The Lean contracts for the same functions (`Txscript/Crypto/Contracts.lean`) were each cross-checked three ways: the Go doc comment, the Lean specification, and the btcec source. A contract is a statement that the Go function equals a Lean function, so it cannot be written down where the two differ. Findings 3 to 8 are the places it could not.
3. The stack proofs (`Txscript/Stack/`) state each method as a list equation for every input. Findings 9 to 11 are inputs where the equation fails or the translated program cannot step.

The Go-side behaviour in findings 3 and 5 was confirmed by executing the fork. The Bitcoin Core side of findings 3, 4 and 5 is the Lean transcription of Core's parser (`Secp256k1.Der.parseLax`, written from `pubkey.cpp` v28.0); Core itself was not executed.

## Summary

| # | Finding | Reachable by a spend | Status |
| --- | --- | --- | --- |
| 1 | Schnorr `s >= n` accepted | Only with a signature whose `s` is below about 2^128 | Fixed in the fork (`8bd1354`) |
| 2 | TapTweak `>= n` reduced instead of failing | Needs a tweak hash above `n`, about 2^-128 | Fixed on the engine path (`f437783`) and in the exported helpers (`69a775c`) |
| 3 | Pre-BIP66 parser rejects long-form lengths Core accepts | Yes, with strict DER off | Fixed in the fork (`d423ffd`): one port of Core's lax parser for every signature; on the snapshot of `bfb9708` the port is proved equal to `Der.parseLax` for every input (`wpParseDERLax`) |
| 4 | Pre-BIP66 parser rejects a mismatched sequence length Core ignores | Yes, with strict DER off | Fixed with finding 3 (`d423ffd`); proved with it (`wpParseDERLax`) |
| 5 | DER parser accepts a trailing byte | No: the engine's BIP66 check rejects first | Gone since `d423ffd`: the strict path uses the lax parser behind the unchanged BIP66 check |
| 6 | Tweaked key at infinity returned as a zero key | Needs a discrete logarithm | Fixed on the engine path (`ccd09aa`) and in the exported helpers (`69a775c`) |
| 7 | Low-S normalisation differs between Go and the rule | No verdict differs if the curve group law holds | The fork normalises `s` like Core since `d423ffd`; `wpECDSAVerify` returns `Ecdsa.verifyEncoded false` without the hypothesis, which is removed |
| 8 | Hash and message length preconditions | No: the engine always passes 32 bytes | Stated as contract preconditions |
| 9 | Goose passes `int32` slice bounds unconverted | Not a behaviour difference | Fork uses `int` bounds since `c0e786e`; the stack proofs on that snapshot no longer assume `SliceInt32Semantics`, which is removed |
| 10 | `RotN` wraps in `int32` | No: the engine calls it with 1 or 2 | Bound stated as a hypothesis |
| 11 | `scriptNum.Bytes` panics on the minimum 64-bit integer | Open: handler proofs must show operands cannot reach it | Precondition on `wpBytes` and `wpPushInt` |
| 12 | `removeOpcodeByData` is not Core's `FindAndDelete` on three input classes | Argued not to change any verdict; not proved | Fixed in the fork (`bfb9708`): a port of Core's `FindAndDelete` |
| 13 | The opcode tables are not in the snapshot | Not a behaviour difference | Transcribed and checked for all 256 bytes; table contents are a heap hypothesis |
| 14 | btcd keys MINIMALIF on the witness version, not the running script | No: the affected scripts cannot contain `OP_IF` | Handlers proved under `IfModeAgrees`; the spend-mode proof must discharge it |
| 15 | `executeOpcode` checks limits in a different order from the rule | Verdicts agree; the error class can differ | Obligation of the `executeOpcode` proof |
| 16 | `OP_CHECKSIG` removes the signature later than Core, and not at all for an empty one | Verdicts agree; a policy error can differ | Left as is; obligation of the `OP_CHECKSIG` proof |
| 17 | `OP_CHECKMULTISIG` checks the dummy element before removing signatures | Verdicts agree; the error reported can differ | Left as is; obligation of the `OP_CHECKMULTISIG` proof |

## 1 · btcec accepts a Schnorr signature with `s >= n`

BIP340 verification fails if `s >= n`, and Bitcoin Core does. btcec v2.5.0's `schnorr.ParseSignature` checks the overflow result of `SetByteSlice` for `r` and discards it for `s`, so an oversized `s` is reduced modulo `n` and the signature can verify. A valid signature `(r, s)` with `s < 2^256 - n` has a second accepted encoding `(r, s + n)`. That needs `s` below about 2^128, an event of probability about 2^-128 per signature.

Upstream btcd fixed this in commit `83d081a` (7 July 2026), the commit directly after the v0.26.0 pin, released in btcec v2.5.1. The fork rejects `s >= n` inside the boundary whichever btcec is linked (`8bd1354`). The btcec bump itself is blocked by an unrelated vet failure ([issue #9](https://github.com/Roasbeef/btc-verified/issues/9)). [Decision D14](decisions.md#d14--align-the-fork-with-the-bips-where-the-library-differs) · [Lean rule](../../BtcVerified/Crypto/Secp256k1/Schnorr.lean)

## 2 · A TapTweak at or above `n` is reduced modulo `n`

BIP341 says to fail if the tweak `t = TapTweak(P || root)` is at or above the group order. `txscript.ComputeTaprootOutputKey` calls `SetBytes` on the tweak and ignores the overflow result. Upstream master still does. Triggering it needs a tagged hash above `n`, about 2^-128.

The engine path fails the commitment since `f437783`. The exported helpers `ComputeTaprootOutputKey`, `ComputeTaprootKeyNoScript`, `TweakTaprootPrivKey`, `VerifyTaprootLeafCommitment` and `TapscriptProof.ToControlBlock` are off the engine path. Since `69a775c` they follow BIP341: each has an error-returning `…Checked` variant that in-tree callers use, and the old functions return nil in the failure case and are deprecated. [Lean rule](../../BtcVerified/Script/Taproot/Tweak.lean)

## 3 · The pre-BIP66 parser rejects long-form lengths

Input: `30 81 06 02 01 01 02 01 01`, a signature whose sequence length uses the one-byte long form. Bitcoin Core parses every ECDSA signature with `ecdsa_signature_parse_der_lax`, which reads this as `(r, s) = (1, 1)`. btcd's path for signatures when strict DER is off (btcec's `parseSig` with `der = false`) rejects it; `ECDSASignatureParsesBER` returns false on the fork. An integer length byte at or above `0x80` is likewise read as a short length by btcd and as a long-form prefix by Core.

This matters only when the DERSIG flag is off, that is for blocks before BIP66 activated. Mainnet history is fixed and btcd syncs it, so no existing block is affected; a network where BIP66 is not active from the start could be. Where `r` is the x coordinate of a curve point, a key can be recovered under which `(r, s)` verifies, so verdicts do differ on such inputs. Since `d423ffd` the fork parses every ECDSA signature with `parseDERLax`, a clause-by-clause Go port of Core's parser that Goose translates with its body, so it can be proved equal to `Der.parseLax`. The strict path keeps the engine's BIP66 check in front of the same parser, as Core does. This loosens pre-BIP66 parsing to match Core. The 6,735-spend verdict corpus is unchanged, and a 300,000-input differential test compares the port with a second rendering of Core's C code. The trusted ECDSA leaf shrank to `ECDSAVerifyRS(pubKey, hash, r, s)` with `r` and `s` already range-checked. The Lean proof of the port against `Der.parseLax` is not yet written. [Witness theorems](Txscript/Crypto/Spec.lean) (`parseLax_longForm`, `parseSignature_longForm`) · [Lean parser](../../BtcVerified/Crypto/Secp256k1/Der.lean)

## 4 · The pre-BIP66 parser rejects a sequence length that does not match

Input: `30 07 02 01 01 02 01 01 00`. Core's lax parser ignores the sequence length and any bytes after `s`, giving `(1, 1)`. btcd's pre-BIP66 path rejects. Same reach and same fix as finding 3. Witnesses: `parseLax_seqLength`, `parseSignature_seqLength`.

## 5 · The strict-DER parser accepts a trailing byte

Input: `30 06 02 01 01 02 01 01 00`. btcec's DER parser accepts it; `Der.isStrict` (BIP66) rejects it. No verdict differs, because the engine's own signature-encoding check runs first and rejects. It is recorded because it makes the parse function alone unequal to the BIP66 rule. Witnesses: `parseSignature_der_trailing`, `isStrict_trailing`.

## 6 · A tweaked key at infinity is returned as a zero key

If `P + t·G` is the point at infinity, BIP341 and Core fail. The fork's `taprootOutputKeyFromTweak` returned a zero key with even parity and no error, so the engine would have compared 32 zero bytes with the witness program. Reaching it needs `t = -log(P)` where `t` is itself the tweak hash of `P`; no input is known. Fixed on the engine path in `ccd09aa`, with a constructed test (`d` known, `t = n - d`). The exported helpers of finding 2 had the same behaviour and were fixed with them in `69a775c`. Witness: `outputKeyOfPoint_infinity`.

## 7 · Low-S normalisation

Core normalises `s` to the low half before verifying, so the Lean rule's `Ecdsa.verifyEncoded` does too. btcec verifies `s` as given. The two verdicts agree exactly when verification is invariant under `s ↦ n - s`, which follows from the curve group law. The group law is not yet proved for the Lean curve specification, so the ECDSA triples that reach the rule take `VerifyNegSInvariant` as a named hypothesis. [Definition](Txscript/Crypto/Spec.lean) · [Issue #5](https://github.com/Roasbeef/btc-verified/issues/5)

## 8 · Length preconditions on hashes and messages

For an ECDSA hash that is not 32 bytes, the library uses the first `min(len, 32)` bytes where the Lean rule rejects. For Schnorr, Go requires a 32-byte message where `Schnorr.verify` accepts any length. The engine only ever passes 32-byte digests, so both are preconditions of the contracts.

## 9 · Goose passes `int32` slice bounds unconverted

`stack.nipN` slices with `int32` bounds (`s.stk[:sz-1]`). Goose converts an index expression to `int` but not slice bounds, and Perennial's slice rule only steps on 64-bit bounds, so the translated `nipN` cannot step in the model. This is a gap in the tools, not a difference in behaviour. The stack proofs carry the missing rule as the typeclass hypothesis `SliceInt32Semantics`. Fork commit `c0e786e` changes those bounds to `int` in `nipN`, `PeekByteArray`, the tokenizer and the opcode-removal helpers. The hypothesis can be dropped once the proofs are moved to a snapshot of that commit; the upstream fix belongs in Goose. [Hypothesis](Txscript/Stack/SliceInt32.lean)

## 10 · `RotN` wraps in `int32`

`entry := 3*n - 1` wraps for `n` between 1,431,655,766 and 2^31 - 1, giving a small positive index, so Go rotates a short stack and returns nil where the list rule fails. The engine calls `RotN` only with 1 and 2. `wpRotN` assumes `3n ≤ 2^31`. The corresponding `2n - 1` in `SwapN` and `OverN` also wraps, but to a negative value on which Go errors, as the rule does; `sint_two_mul_sub_one` proves that. [Proof](Txscript/Stack/Loops.lean)

## 11 · `scriptNum.Bytes` panics on the minimum 64-bit integer

For `n = -2^63`, negation overflows, the loop does not run, and the code indexes an empty slice. `ScriptNum.encode` is total. `wpBytes` and `wpPushInt` assume `n ≠ -2^63`. Each arithmetic handler proof must discharge that from its operand bounds: operands are at most four bytes, so results fit in five. [Proof](Txscript/Stack/Push.lean)

## 12 · `removeOpcodeByData` is not Core's `FindAndDelete`

Before a legacy signature check, Core removes every occurrence of the pushed signature from the script code with `FindAndDelete`; the Lean rule does the same (`Script.findAndDelete code (pushEncoding sig)`). btcd's `removeOpcodeByData` differs on three classes of input.

1. Empty signature. On the script `00 ac`, the rule deletes every `OP_0`, since the push of an empty signature is the byte `00`, and returns `ac`. Go returns the script unchanged because it does nothing for an empty signature.
2. One-byte signature with value at most 16. For the signature `05` on the script `01 05 ac`, the rule removes `01 05`. Go keeps it, because it only removes pushes it considers canonical and `OP_DATA_1 0x05` is not.
3. Malformed tail after a match. For the signature `77 88` on the script `02 77 88 4c`, the rule returns `4c`. Go returns the empty script, dropping the unparsed tail once a match was made.

All three were then confirmed by executing the old Go function (`TestOldRemoveOpcodeByDataBehaviour` in the fork). The one-byte case covers signature values `00` to `10`; `81` was never a difference.

The argument that no verdict changes: an empty or one-byte signature never verifies, `OP_CHECKMULTISIG` succeeds only if every signature verifies, and the engine rejects scripts that do not tokenize before executing, so case 3 cannot arise there. That argument has not been turned into a theorem. The tokenizer proofs stop at this function. Since `bfb9708` the fork removes signatures with `findAndDelete` and `pushEncoding`, a port of Core's functions that Goose translates with bodies, so they can be proved equal to the Lean `findAndDelete` outright; that proof is not yet written. The 6,735-spend corpus is unchanged, and a 300,000-case differential test compares the port with a second rendering of Core's C++. For signatures longer than one byte on scripts that tokenize, the result is identical to the old function.

Two differences in the order of checks remain and are left alone, because they change only which policy error is raised first: Core runs `FindAndDelete` before the signature-encoding checks in `OP_CHECKSIG` and for an empty signature too, where btcd returns early on an empty signature; and btcd checks the `OP_CHECKMULTISIG` dummy element before removing signatures, where Core checks it after. The related `OP_CODESEPARATOR` removal, `removeOpcodeRaw`, agrees with Core's script-code serialisation on every script that tokenizes and differs on scripts that do not, which the engine never executes. Found while stating the triple for `removeOpcodeByData`. [Lean rule](../../BtcVerified/Script/Interpreter/FindAndDelete.lean) · [Tokenizer proofs](Txscript/Tokenizer/)

## 13 · The opcode tables are not in the snapshot

Goose's package initialiser is dropped because it needs a model of `bufio`, so `opcodeArray`, `opcodeArrayRef` and `successOpcodes` are global names without contents in the snapshot. The tokenizer proofs transcribe both tables from `opcode.go`, check all 256 entries against the Lean rule by kernel evaluation (`opcodeLength_cases`, `opcodeLength_token`, `successOpcodeTable_eq`), and assume as a heap hypothesis (`isOpcodeTable`, `isSuccessTable`) that the globals hold those tables. The engine-level proof must discharge that hypothesis from package initialisation, or the tables must be made compile-time constants in the fork. The same applies to `groupOrder`, `halfOrder` and the tag strings the boundary proofs assume are initialised. [Tables](Txscript/Tokenizer/Table.lean)

## 14 · MINIMALIF is keyed on the witness version

`popIfBool` decides whether `OP_IF` requires a minimal argument from the engine's witness version and Taproot context, not from which script is running. For a version 1 spend it therefore applies the Tapscript rule to the scriptSig, the scriptPubKey and a P2SH redeem script as well, which the Lean rule runs as base scripts. Example: `OP_IF` on the item `02` fails in btcd and takes the branch in the rule. A spend cannot reach it, because in a version 1 spend those scripts are empty, push-only or the witness-program template, and none contains `OP_IF`. For version 0 the same keying applies the MINIMALIF policy flag to every script of the spend where Core applies it only to the witness script; that is policy only.

The conditional handlers are proved under `IfModeAgrees`, which says btcd's test agrees with the rule's signature version. It holds in Tapscript, in every legacy script without a witness program, and in version 0 scripts with the policy flag off. The spend-mode proof must show the remaining scripts never execute `OP_IF`. Found while stating the triple for `popIfBool`. [Handlers](Txscript/Engine/If.lean)

## 15 · Order of the per-opcode checks

btcd's `executeOpcode` checks, in order: disabled opcode, `OP_VERIF` and `OP_VERNOTIF`, then the opcode count or else the push size, then whether the branch is skipped. The rule checks push size, opcode count, then disabled. Both check the stack size after a successful step. The verdict is the same, since each check that fails in one fails in the other; which error is reported differs only when two checks fail on the same opcode. btcd skips the push-size check for counted opcodes, which carry no data. Several handlers likewise fail with a different error class from the rule on the same input (`OP_FROMALTSTACK` on an empty alt stack, a non-number operand to `OP_ADD`). The handler template therefore asks only that an error on one side is an error on the other. Showing the orders agree at verdict level is an obligation of the `executeOpcode` proof. [Handler template](Txscript/Engine/Handler.lean)

## 16 · `OP_CHECKSIG` removes the signature later than Core

In Core's `OP_CHECKSIG` for base scripts, `FindAndDelete` runs first, for every signature including an empty one, followed by the check that the script code was not changed (a policy flag, CONST_SCRIPTCODE), and only then the signature and public-key encoding checks (`interpreter.cpp` v28.0, lines 320 to 343). btcd returns early on an empty signature. For a non-empty one it removes the signature inside the verifier, after the encoding checks and after parsing, and applies the constant-script-code check after verification.

The verdict under consensus flags is the same, because the order changes only which check fails first and no signature hash is computed in the cases that differ. What can differ is the policy error: with CONST_SCRIPTCODE set, an empty signature over a script code that contains `OP_0` is an error in Core and pushes false in btcd. The fork was left unchanged here. The proof of `opcodeCheckSig` against the rule must show the two orders give the same verdict. Found when the fork's signature removal was compared with Core call site by call site (fork commit `bfb9708`). Not executed against Core.

## 17 · `OP_CHECKMULTISIG` checks the dummy element first

btcd checks the extra stack element that `OP_CHECKMULTISIG` consumes (it must be empty under the NULLDUMMY flag, BIP147) before it removes the signatures from the script code and before any signature is verified. Core checks it after the verification loop. If the element is non-empty under the flag, both fail the script: btcd immediately, Core either earlier in the loop on another error or at the dummy check. If it is empty, both take the same path. So only the error reported can differ. The fork was left unchanged. The proof of `opcodeCheckMultiSig` must show the orders agree at verdict level. Found in the same comparison as finding 16. Not executed against Core.

## 18 · BIP143 sighash: the input index must name an input

`calcWitnessSignatureHashRaw` returns an error for an index past the last input, and its triple assumes the index is not negative; the Lean `witnessV0` is total and returns the constant `one` there. This is a precondition of the triple, not a difference in the rule: the engine passes its own input index, which always names an input. Proved in `wpCalcWitnessSignatureHashRaw`. [Triple](Txscript/Sighash/WitnessV0.lean)

## 19 · BIP143 sighash: the script code of a P2WPKH program

The Go function accepts either the 22-byte P2WPKH program or its 25-byte P2PKH script code and hashes the latter in both cases; the Lean `witnessV0` takes the script code as given. The triple states the Go behaviour through `witnessScriptCode`, which is the identity on every script code the engine passes. [Triple](Txscript/Sighash/WitnessV0.lean)

## 20 · Legacy sighash: the input index must name an input

For an index past the last input, outside the SIGHASH_SINGLE case both sides define, the Go function has no meaningful result and the Lean `legacy` returns `one`. The triple for `calcSignatureHash`, not yet written, will assume the index names an input, as the engine guarantees. Read from the Go source; not machine-checked.

## 21 · Taproot sighash: one spent output per input

The Lean `taproot` returns `none` unless the list of spent outputs has one entry per input. The Go function does not check the length; it relies on the prevout fetcher supplying every entry. The triples take `ownPrevOuts` with a list of that length as a precondition, which the engine-setup proof must establish. Read from the Go source; not machine-checked. [Predicates](Txscript/Sighash/Repr.lean)
