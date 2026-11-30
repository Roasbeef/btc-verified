# Reading a triple

btcd decides whether a stack item counts as true with a nine-line Go function, `asBool`. The Lean rule decides the same question with `castToBool`. What does it mean to say the two agree, and what does Lean check when it accepts that statement? The statement is a triple. Every Go proof in this repository is one. [Verification ladder](verification-ladder.md) · [Wiki index](README.md)

## Before, code, after

A triple has three parts.

```
{ before }  code  { after }
```

Read it as: if `before` holds when the code starts, the code does not crash or touch memory it was not given, and if it returns, `after` holds.

Here is the one for `asBool`, with the notation removed:

```
{ the slice sl holds the bytes bs }
    asBool(sl)
{ returns castToBool(bs);  sl still holds bs }
```

The first line says we have a byte slice and know its contents. The code is the Go function as Goose translated it. The last line says the return value is what the Lean rule gives for those bytes, and the slice comes back unchanged. That last line is the point of the whole exercise: it ties a Go function to a Lean definition.

The checked statement reads the same way. `sl ↦* bs` is "the slice `sl` holds `bs`", and `RET` introduces the return value. [Theorem `wpAsBool`](../Verification/Btcd/TxscriptAsBool.lean) · [Lean rule `castToBool`](../BtcVerified/Script/Bool.lean)

```lean
theorem wpAsBool (sl : GoSlice) (bs : List w8) (dq : DFrac) :
    {{ sl ↦*{dq} bs }}
      asBool sl
    {{ RET #(castToBool (bs.map UInt8.ofBitVec)); sl ↦*{dq} bs }}
```

## Owning memory

The `before` and `after` parts list facts, and they also list which memory the function may use. `sl ↦* bs` is a permission as well as a fact: this code may read the slice, and here is what is in it.

A function can touch only the memory its precondition hands it. Anything the triple does not mention is untouched. That keeps proofs small. The proof of `asBool` knows nothing about the engine, the transaction or the other stack items, and nothing proved about those can be disturbed by it.

Permissions come in strengths. Stack item bytes are held read-only and permanently, because btcd's stack items share memory with the script and with each other: `OP_DUP` pushes the same slice twice. Read-only permission can be copied freely, so that sharing costs nothing in the proofs. The stack's own slice of items is held in full, because pushes and pops change it. [Stack predicate `ownStack`](../Verification/Btcd/TxscriptStack.lean)

## Triples compose

Once a function has a triple, its callers use the triple and never look inside the function again.

`PopBool` pops the top item and converts it. Its proof applies the triple for `PopByteArray`, feeds that triple's `after` into the `before` of `asBool`'s triple, and is done. It takes 35 lines, on top of a 207-line proof of the slicing underneath that it never repeats. [Theorem `wpPopBool`](../Verification/Btcd/Txscript/Stack/Pop.lean) · [Slicing proof `wpInternalNipN`](../Verification/Btcd/Txscript/Stack/Nip.lean)

A larger data structure gets a named permission so callers need not see its layout. `ownStack s minimal items` says the Go stack at `s` represents the Lean list `items`, top item first. The triple for `PopBool` is then a statement about lists:

```
{ ownStack s items }
    s.PopBool()
{ if items = item :: rest:  returns (castToBool item, nil);  ownStack s rest
  if items = []:            returns (false, the stack error);  ownStack s [] }
```

Both outcomes are in the `after` part. A triple that covered only the success case would say nothing when the stack is empty, and the engine's verdict depends on that error.

## Assumed triples

The cryptographic functions that call btcec are not proved. Each has a triple that is taken as a hypothesis: `SchnorrVerify` returns what the Lean `Schnorr.verify` returns, and so on. They are collected in one structure, `ScriptCryptoContracts`, which every theorem that depends on them takes as a parameter. A reader can see the full trusted set in one file, and Lean's axiom audit shows none of it has been smuggled in as an axiom. [Contracts](../Verification/Btcd/Txscript/Crypto/Contracts.lean) · [What is trusted](../Verification/Btcd/Txscript/Crypto/README.md) · [Issue #5](https://github.com/Roasbeef/btc-verified/issues/5)

Writing such a triple is itself a test of the implementation against the rule. It states that a Go function equals a Lean function for every input, so it cannot be proved where they differ; the proof then needs a precondition, or the implementation is aligned with the specification. The [register](../Verification/Btcd/findings.md) records the preconditions, assumptions and specification alignments that came from writing triples.

## What a triple does not say

A triple says "if the code returns". It does not say the code returns. A loop needs a separate argument that some quantity shrinks on every pass; the proofs note that quantity beside each loop invariant. For `asBool` it is the number of bytes left to inspect.

A triple is a claim about the translated program under Perennial's rules for Go. The translator, those rules, and the Go compiler and runtime are trusted at this rung. Preconditions matter too: `PopBool`'s triple assumes fewer than 2^31 stack items, which the consensus limit of 1,000 supplies. [What each rung trusts](verification-ladder.md#what-each-rung-trusts)

## Where it ends up

The goal of the Go-source rung is one triple at the top:

```
{ an engine set up for this transaction input }
    Execute()
{ returns success exactly when the Lean scriptCheck accepts the spend }
```

Every triple proved so far is a step its proof will apply: the stack methods, number decoding, the tokenizer, the hashes, the lax DER parser, the BIP143 sighash, and 64 of the 69 opcode handlers ([engine guide](../Verification/Btcd/Txscript/Engine/README.md)). They compose, through the signature handlers, Taproot verification, `NewEngine`, the dispatch and execution loop, into the top-level theorem `newEngine_execute_any`, which holds under the assumptions listed in the [proof guide](../Verification/Btcd/README.md#the-go-source-statement). Next is discharging those assumptions ([issue #10](https://github.com/Roasbeef/btc-verified/issues/10)). [Current handoff](../docs/next.md) · [Go proofs and how to build them](../Verification/Btcd/README.md)
