import TxscriptGoose
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Struct points-to instances for `parsedSigInfo`

  `opcodeCheckMultiSig` allocates one `parsedSigInfo` per signature and reads
  and writes its fields through the pointer. A whole-struct points-to needs a
  `TypedPointsto` instance, and field loads and stores through it need
  `AccessStrict` instances; these are the instances Goose's `proofgen` emits,
  in the form of `Struct.lean`, proved by its tactics.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [txscript.v2.parsedSigInfo.TypeAssumptions]

local notation "infoField" => structFieldRef txscript.v2.parsedSigInfo

/-- Points-to of a `parsedSigInfo`: one points-to per field (Goose `proofgen`). -/
noncomputable instance parsedSigInfo_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.parsedSigInfo where
  typedPointstoDef l v dq := iprop(
    "signature" ∷ typedPointsto (infoField go!"signature" l) v.signature' dq ∗
    "parses" ∷ typedPointsto (infoField go!"parses" l) v.parses' dq ∗
    "parsed" ∷ typedPointsto (infoField go!"parsed" l) v.parsed' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `parsedSigInfo` value is typed by its underlying struct type (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.parsedSigInfo
      txscript.v2.parsedSigInfo.underlying := by
  solve_into_val_typed_struct

/-- Loading field `signature` through a `parsedSigInfo` points-to (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_access_load_signature (l : Loc)
    (v : txscript.v2.parsedSigInfo) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (infoField go!"signature" l) v.signature' dq)
      (typedPointsto (infoField go!"signature" l) v.signature' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `signature` through a `parsedSigInfo` points-to (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_access_store_signature (l : Loc)
    (v : txscript.v2.parsedSigInfo) (y : GoSlice) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (infoField go!"signature" l) v.signature' (DFrac.own 1))
      (typedPointsto (infoField go!"signature" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with signature' := y } : txscript.v2.parsedSigInfo)
        (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `parses` through a `parsedSigInfo` points-to (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_access_load_parses (l : Loc)
    (v : txscript.v2.parsedSigInfo) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (infoField go!"parses" l) v.parses' dq)
      (typedPointsto (infoField go!"parses" l) v.parses' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `parses` through a `parsedSigInfo` points-to (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_access_store_parses (l : Loc)
    (v : txscript.v2.parsedSigInfo) (y : Bool) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (infoField go!"parses" l) v.parses' (DFrac.own 1))
      (typedPointsto (infoField go!"parses" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with parses' := y } : txscript.v2.parsedSigInfo)
        (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading field `parsed` through a `parsedSigInfo` points-to (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_access_load_parsed (l : Loc)
    (v : txscript.v2.parsedSigInfo) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (infoField go!"parsed" l) v.parsed' dq)
      (typedPointsto (infoField go!"parsed" l) v.parsed' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing field `parsed` through a `parsedSigInfo` points-to (Goose
`proofgen`). -/
noncomputable instance parsedSigInfo_access_store_parsed (l : Loc)
    (v : txscript.v2.parsedSigInfo) (y : Bool) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (infoField go!"parsed" l) v.parsed' (DFrac.own 1))
      (typedPointsto (infoField go!"parsed" l) y (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with parsed' := y } : txscript.v2.parsedSigInfo)
        (DFrac.own 1)) := by
  solve_pointsto_access_struct

end

end Sig
end TxscriptEngine
end
end Perennial
