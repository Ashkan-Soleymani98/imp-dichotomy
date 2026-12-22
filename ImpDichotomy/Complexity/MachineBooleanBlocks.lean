import ImpDichotomy.Complexity.MachineBlockScopes
import ImpDichotomy.Complexity.MachineEqualityTransform

/-!
# Actual raw variable-block interpretation program

Each explicit source declaration produces the fixed number of column
slots. Original constraints use fixed per-relation scope recipes. A
universe constraint is emitted for every original declaration, including
unused variables. This module certifies runtime on all raw inputs; typed
interpretation correctness is a separate subsequent theorem.
-/

namespace ImpDichotomy.Complexity.BooleanBlockMachine

open Turing Computability MachineComposition

def declarations (dimension : ℕ) (xs : List Unit) : List Unit :=
  xs.flatMap (fun _ => List.replicate dimension ())

noncomputable def declarationsComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding
      UnboundedParserMachine.declarationEncoding (declarations dimension) :=
  ListFlattenMachine.flatMapComputableInPolyTime PrefixParserMachine.unitEncoding PrefixParserMachine.unitEncoding
    (fun _ : Unit => List.replicate dimension ())
    (constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding UnboundedParserMachine.declarationEncoding
      (List.replicate dimension ()))

def transform {b : ℕ} (table : Fin b → BlockScopeMachine.Recipe)
    (dimension : ℕ) (columns : List ℕ) (raw : BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData :=
  (declarations dimension raw.1,
    (raw.2.1.map (BlockScopeMachine.constraint table dimension) ++
      (UnitVectorMachine.indices raw.1).map (BlockScopeMachine.domainConstraint b dimension columns), []))

noncomputable def computableInPolyTime {b : ℕ} (table : Fin b → BlockScopeMachine.Recipe)
    (dimension : ℕ) (columns : List ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding UnboundedParserMachine.inputEncoding
      (transform table dimension columns) := by
  let ein := UnboundedParserMachine.inputEncoding
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hd := productFirstTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hb := productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hc := MachineComposition.comp hb (productFirstTotalComputableInPolyTime ec et)
  have hnewdecls := MachineComposition.comp hd (declarationsComputableInPolyTime dimension)
  have hcs := MachineComposition.comp hc (encodedListMapComputableInPolyTime
    UnboundedParserMachine.constraintEncoding UnboundedParserMachine.constraintEncoding
    (BlockScopeMachine.constraint table dimension) (BlockScopeMachine.constraintComputableInPolyTime table dimension))
  have hcols := MachineComposition.comp hd EqualityTransformMachine.declarationAdapter
  have hi := MachineComposition.comp hcols UnitVectorMachine.indicesComputableInPolyTime
  have hds := MachineComposition.comp hi (encodedListMapComputableInPolyTime finEncodingNatBool
    UnboundedParserMachine.constraintEncoding (BlockScopeMachine.domainConstraint b dimension columns)
    (BlockScopeMachine.domainComputableInPolyTime b dimension columns))
  have hall := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hds)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  have hz := constantEncodedComputableInPolyTime ein et []
  have hbody := fanoutComputableInPolyTime ProductMachine.Symbol.separator hall hz
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hnewdecls hbody

theorem declarations_length (dimension : ℕ) (xs : List Unit) :
    (declarations dimension xs).length = xs.length * dimension := by
  simp [declarations]

end ImpDichotomy.Complexity.BooleanBlockMachine
