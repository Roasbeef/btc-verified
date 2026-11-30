import BtcVerified.Script.Sighash.Legacy

/-!
  # The transaction copy the legacy signature hash serializes

  Go's `calcSignatureHash` (`sighash.go`) does not build the legacy preimage
  field by field: it removes `OP_CODESEPARATOR` from the script code
  (`removeOpcodeRaw`), makes a copy of the transaction (`shallowCopyTx`),
  blanks the copy's `scriptSig`s, sequences and outputs as the hash type asks,
  cuts its inputs to the signed one under `SIGHASH_ANYONECANPAY`, and
  serializes the copy with `SerializeNoWitness` followed by the hash type.
  `legacyCopyBody` is that copy as a Lean `TxBody`, and
  `legacyPreimage_eq_encode` proves that its encoding followed by the hash type
  is the Lean rule's `legacyPreimage`, given a script whose encoding is the
  rule's script-code serialization.

  The rule serializes the script code as a CompactSize count of the script's
  length less its separators followed by the bytes kept
  (`serializeLegacyScriptCode`), while Go writes the bytes `removeOpcodeRaw`
  returns with their own length. `serializeScriptCode_removeCodeSeparators`
  proves the two agree on a script that tokenizes to its end (`parsesFully`).

  Checked claims:
  * `read_codeSeparator`: `OP_CODESEPARATOR` reads as a one-byte token.
  * `removeCodeSeparators_length_add`,
    `serializeScriptCode_removeCodeSeparators`: on a script that tokenizes to
    its end, the separator-free bytes are the script's length less its
    separators, and their CompactSize serialization is
    `serializeLegacyScriptCode`.
  * `legacyPreimage_eq_encode`: as above.
-/

namespace Perennial.TxscriptSighash

open BtcVerified BtcVerified.Script BtcVerified.Script.Sighash BtcVerified.Serialize

/-- `OP_CODESEPARATOR` reads as a one-byte token with no data. -/
theorem read_codeSeparator (rest : List UInt8) :
    Token.read opCodeSeparator rest = some (⟨opCodeSeparator, []⟩, rest) := by
  simp [Token.read, opCodeSeparator, Token.lengthFieldSize, Token.directPushLength, decodeBitVecLE]

/-- Whether every token of a script reads: the script tokenizes to its end
(btcd's `checkScriptParses`). -/
def parsesFully : List UInt8 → Bool
  | [] => true
  | op :: rest =>
    match _hr : Token.read op rest with
    | none => false
    | some (_, rest') => parsesFully rest'
termination_by script => script.length
decreasing_by exact Token.read_progress _hr

/-- On a script that tokenizes to its end, the separator-free script code is
as long as the script less its separators. -/
theorem removeCodeSeparators_length_add (s : List UInt8) (h : parsesFully s = true) :
    (removeCodeSeparators s).length + countCodeSeparators s = s.length := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    match s, h with
    | [], _ =>
      simp only [List.length_nil] at hn
      subst hn
      simp [removeCodeSeparators, countCodeSeparators]
    | op :: rest, h =>
      rw [parsesFully] at h
      split at h
      · simp at h
      · rename_i t rest' hr
        have e1 : removeCodeSeparators (op :: rest) =
            (if op = opCodeSeparator then [] else (op :: rest).take t.byteSize) ++
              removeCodeSeparators rest' := by
          rw [removeCodeSeparators]; split <;> simp_all
        have e2 : countCodeSeparators (op :: rest) =
            (if op = opCodeSeparator then 1 else 0) + countCodeSeparators rest' := by
          rw [countCodeSeparators]; split <;> simp_all
        rw [e1, e2]
        have hc := Token.read_consumes hr
        have hlt := Token.read_progress hr
        have ih' := ih rest'.length (by rw [← hn]; exact hlt) rest' h rfl
        by_cases hop : op = opCodeSeparator
        · subst hop
          rw [read_codeSeparator] at hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [ite_true, List.nil_append] at ih' ⊢
          rw [← hn]; simp only [List.length_cons]; omega
        · simp only [hop, ite_false, List.length_append, List.length_take] at ih' ⊢
          have hbs := hc.2.2.2
          rw [← hn]
          simp only [List.length_cons] at hbs ⊢
          omega

/-- On a script that tokenizes to its end, the script code serialized with its
separators removed (CompactSize length of the bytes kept, then the bytes) is
the legacy serialization `serializeLegacyScriptCode`. -/
theorem serializeScriptCode_removeCodeSeparators (s : List UInt8) (h : parsesFully s = true) :
    serializeScriptCode (removeCodeSeparators s) = serializeLegacyScriptCode s := by
  have := removeCodeSeparators_length_add s h
  simp only [serializeScriptCode, serializeLegacyScriptCode]
  congr 3
  omega

/-! ## The transaction copy Go's `calcSignatureHash` serializes -/

/-- Input `x.1` at position `x.2` of Go's modified copy: the signed input (at
`idx`) carries the processed script code `sc`, every other input the empty
script and, when `zeroSeq` holds, sequence 0. -/
def legacyCopyInput (sc : Script) (zeroSeq : Bool) (idx : Nat) (x : TxIn × Nat) : TxIn :=
  let signed := x.2 == idx
  { prevout := x.1.prevout
    scriptSig := if signed then sc else emptyScript
    sequence := if !signed && zeroSeq then 0 else x.1.sequence }

/-- The inputs of Go's modified copy: every input blanked by `legacyCopyInput`,
or under `SIGHASH_ANYONECANPAY` only the signed one. -/
def legacyCopyInputs (sc : Script) (inputs : List TxIn) (idx : Nat) (hashType : UInt32) :
    List TxIn :=
  let zeroSeq := isNone hashType || isSingle hashType
  if anyoneCanPay hashType then
    match inputs[idx]? with
    | some x => [legacyCopyInput sc zeroSeq idx (x, idx)]
    | none => []
  else inputs.zipIdx.map (legacyCopyInput sc zeroSeq idx)

/-- The outputs of Go's modified copy: none under `SIGHASH_NONE`; under
`SIGHASH_SINGLE` `idx` blanked outputs and the output at `idx`; otherwise
every output. -/
def legacyCopyOutputs (outputs : List TxOut) (idx : Nat) (hashType : UInt32) : List TxOut :=
  if isNone hashType then []
  else if isSingle hashType then
    match outputs[idx]? with
    | some o => List.replicate idx blankOutput ++ [o]
    | none => []
  else outputs

/-- The copy has at most as many inputs as the body. -/
theorem legacyCopyInputs_length_le (sc : Script) (inputs : List TxIn) (idx : Nat)
    (hashType : UInt32) : (legacyCopyInputs sc inputs idx hashType).length ≤ inputs.length := by
  unfold legacyCopyInputs
  split
  · split
    · rename_i x hx
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp; omega
    · simp
  · simp

/-- The copy has at most as many outputs as the body. -/
theorem legacyCopyOutputs_length_le (outputs : List TxOut) (idx : Nat) (hashType : UInt32) :
    (legacyCopyOutputs outputs idx hashType).length ≤ outputs.length := by
  unfold legacyCopyOutputs
  split
  · simp
  · split
    · split
      · rename_i o ho
        have := (List.getElem?_eq_some_iff.mp ho).1
        simp; omega
      · simp
    · simp

/-- Go's modified copy of the body: version and lock time unchanged, inputs and
outputs as `legacyCopyInputs` and `legacyCopyOutputs`. -/
def legacyCopyBody (sc : Script) (body : TxBody) (idx : Nat) (hashType : UInt32) : TxBody :=
  { version := body.version
    inputs := ⟨legacyCopyInputs sc body.inputs.val idx hashType,
      lt_of_le_of_lt (legacyCopyInputs_length_le _ _ _ _) body.inputs.property⟩
    outputs := ⟨legacyCopyOutputs body.outputs.val idx hashType,
      lt_of_le_of_lt (legacyCopyOutputs_length_le _ _ _) body.outputs.property⟩
    lockTime := body.lockTime }

/-- An input encodes to its outpoint, its CompactSize-prefixed `scriptSig` and
its sequence. -/
theorem encode_txIn (i : TxIn) :
    Codec.encode i = Codec.encode i.prevout ++ Codec.encode i.scriptSig ++
      Codec.encode i.sequence := by
  change Codec.encode i.prevout ++ (Codec.encode i.scriptSig ++ Codec.encode i.sequence) = _
  rw [List.append_assoc]

/-- The encoding of a mapped list is the concatenation of the encodings of the
images. -/
theorem encodeElems_map {α β : Type} [Codec β] (f : α → β) (l : List α) :
    encodeElems (l.map f) = (l.map fun x => Codec.encode (f x)).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encodeElems, ih]

/-- The encoding of a concatenation is the concatenation of the encodings. -/
theorem encodeElems_append' {α : Type} [Codec α] (a b : List α) :
    encodeElems (a ++ b) = encodeElems a ++ encodeElems b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [encodeElems, ih]

/-- The encoding of `n` copies is `n` copies of the encoding. -/
theorem encodeElems_replicate {α : Type} [Codec α] (n : Nat) (x : α) :
    encodeElems (List.replicate n x) = (List.replicate n (Codec.encode x)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encodeElems, ih]

/-- **The legacy preimage is the encoding of Go's modified copy followed by the
hash type**: given a script `sc` whose encoding is the legacy serialization of
the script code, an index naming an input and, under `SIGHASH_SINGLE`, an
output, `legacyPreimage` is `Codec.encode (legacyCopyBody sc body idx hashType)`
followed by the four bytes of the hash type. -/
theorem legacyPreimage_eq_encode (code : List UInt8) (sc : Script) (body : TxBody) (idx : Nat)
    (hashType : UInt32) (hsc : Codec.encode sc = serializeLegacyScriptCode code)
    (hin : idx < body.inputs.val.length)
    (hout : isSingle hashType = true → idx < body.outputs.val.length) :
    legacyPreimage code body idx hashType =
      Codec.encode (legacyCopyBody sc body idx hashType) ++ Codec.encode hashType := by
  have hpt : ∀ (zs : Bool) (x : TxIn × Nat), Codec.encode (legacyCopyInput sc zs idx x) =
      serializeLegacyInput code zs (x.2 == idx) (x.1.prevout, x.1.sequence) := by
    intro zs x
    rw [encode_txIn]
    cases h : (x.2 == idx) <;>
      simp only [legacyCopyInput, h, serializeLegacyInput, ite_true, ite_false,
        Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, hsc]
  have hins : legacyInputs code (inputCommitments body) idx hashType =
      Codec.encode (⟨legacyCopyInputs sc body.inputs.val idx hashType,
        lt_of_le_of_lt (legacyCopyInputs_length_le _ _ _ _) body.inputs.property⟩ :
          CountedList TxIn) := by
    change _ = encodeCountedList _
    unfold legacyInputs legacyCopyInputs encodeCountedList
    obtain ⟨x, hx⟩ : ∃ x, body.inputs.val[idx]? = some x := ⟨_, List.getElem?_eq_getElem hin⟩
    split
    · simp only [inputCommitments_getElem?, hx, Option.map_some, List.length_singleton,
        encodeElems, List.append_nil]
      rw [hpt]
      simp
    · simp only [List.length_map, List.length_zipIdx, inputCommitments_length, encodeElems_map]
      congr 1
      simp only [inputCommitments, List.zipIdx_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp [hpt]
  have houts : legacyOutputs body.outputs idx hashType =
      Codec.encode (⟨legacyCopyOutputs body.outputs.val idx hashType,
        lt_of_le_of_lt (legacyCopyOutputs_length_le _ _ _) body.outputs.property⟩ :
          CountedList TxOut) := by
    change _ = encodeCountedList _
    unfold legacyOutputs legacyCopyOutputs encodeCountedList
    split
    · rfl
    · split
      · rename_i hs
        obtain ⟨o, ho⟩ : ∃ o, body.outputs.val[idx]? = some o :=
          ⟨_, List.getElem?_eq_getElem (hout hs)⟩
        simp only [ho, List.length_append, List.length_replicate, List.length_singleton]
        rw [encodeElems_append', encodeElems_replicate]
        simp [encodeElems]
      · rfl
  unfold legacyPreimage
  rw [hins, houts]
  change _ = (Codec.encode body.version ++ (Codec.encode _ ++ (Codec.encode _ ++
    Codec.encode body.lockTime))) ++ _
  simp only [List.append_assoc]
  rfl

end Perennial.TxscriptSighash
