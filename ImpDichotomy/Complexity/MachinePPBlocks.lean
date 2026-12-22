import ImpDichotomy.Complexity.MachineListTake
import ImpDichotomy.Complexity.MachineConstantTags

/-!
# Actual finite pp-gadget lookup and fresh-block offsets

The table is fixed preprocessing data. Declarations are explicit lists,
not unary materializations of arbitrary binary counts. Each offset is
computed from the exact sizes of earlier gadget copies. Source lists
remain stack context during indexed mapping.
-/

namespace ImpDichotomy.Complexity.PPExpansionMachine

open Turing Computability MachineComposition

abbrev Block := List Unit × (List BinaryInput.Unbounded.ConstraintData × List ℕ)

def blockEncoding : FinEncoding Block :=
  ProductMachine.encoding UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.natListEncoding)

def block {b : ℕ} (table : Fin b → Block) (name : ℕ) : Block :=
  match ConstantTagMachine.lookup 0 (id : Fin b → Fin b) name with
  | none => ([], ([], []))
  | some i => table i

noncomputable def blockComputableInPolyTime {b : ℕ} (table : Fin b → Block) :
    TM2ComputableInPolyTime finEncodingNatBool blockEncoding (block table) := by
  exact MachineComposition.comp (ConstantTagMachine.computableInPolyTime 0 (id : Fin b → Fin b))
    (finiteInputFunctionComputableInPolyTime blockEncoding .separator
      (fun index : Option (Fin b) => match index with | none => ([], ([], [])) | some i => table i))

theorem block_name {b : ℕ} (table : Fin b → Block) (i : Fin b) : block table i.val = table i := by
  unfold block
  rw [show i.val = 0 + i.val by omega, ConstantTagMachine.lookup_tag]
  rfl

def extra {b : ℕ} (table : Fin b → Block) (c : BinaryInput.Unbounded.ConstraintData) : List Unit :=
  (block table c.1).1

noncomputable def extraComputableInPolyTime {b : ℕ} (table : Fin b → Block) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding
      UnboundedParserMachine.declarationEncoding (extra table) := by
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hb := MachineComposition.comp hn (blockComputableInPolyTime table)
  exact MachineComposition.comp hb (productFirstTotalComputableInPolyTime
    UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.natListEncoding))

def extraDeclarations {b : ℕ} (table : Fin b → Block) (cs : List BinaryInput.Unbounded.ConstraintData) : List Unit :=
  cs.flatMap (extra table)

noncomputable def extrasComputableInPolyTime {b : ℕ} (table : Fin b → Block) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintListEncoding
      UnboundedParserMachine.declarationEncoding (extraDeclarations table) :=
  ListFlattenMachine.flatMapComputableInPolyTime UnboundedParserMachine.constraintEncoding
    PrefixParserMachine.unitEncoding (extra table) (extraComputableInPolyTime table)

abbrev Context := ℕ × List BinaryInput.Unbounded.ConstraintData
def contextEncoding : FinEncoding Context :=
  ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.constraintListEncoding

def offset {b : ℕ} (table : Fin b → Block) (pair : ℕ × Context) : ℕ :=
  pair.2.1 + (extraDeclarations table (pair.2.2.take pair.1)).length

noncomputable def offsetComputableInPolyTime {b : ℕ} (table : Fin b → Block) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool contextEncoding)
      finEncodingNatBool (offset table) := by
  have hi := productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding
  have hn := MachineComposition.comp hc
    (productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.constraintListEncoding)
  have hcs := MachineComposition.comp hc
    (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.constraintListEncoding)
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hi)
    (ListTakeMachine.computableInPolyTime UnboundedParserMachine.constraintEncoding)
  have he := MachineComposition.comp hp (extrasComputableInPolyTime table)
  have hl := MachineComposition.comp he (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hadd := MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hl) hadd

end ImpDichotomy.Complexity.PPExpansionMachine
