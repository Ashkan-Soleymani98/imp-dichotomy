import ImpDichotomy.Complexity.MachineIndexedPrimeEquations
import ImpDichotomy.Complexity.MachineLinearQuotient
import ImpDichotomy.Complexity.RelationPaletteCorrectness
import ImpDichotomy.Complexity.MachineContextBooleanScans

/-!
# Actual table classification and indexed equation output

Two fixed palette symbols retain the complete local domain vector and the
quotient table separately. Empty tables therefore retain their local
domain metadata, including at arity zero. Classification, dynamic domain
lookup, row sanitization, and column arithmetic are all actual machines.
The feasibility flag scans declared variables only.
-/

namespace ImpDichotomy.Complexity.LinearEquationTemplateMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m R : ℕ}

abbrev Template (D : Type) (R : ℕ) :=
  RelationPaletteMachine.Palette (Finset D) R × RelationPaletteMachine.Palette (Finset D) R

abbrev inputEncoding := LinearQuotientMachine.constraintInputEncoding (D := D)

def localDomains (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) : List (Finset D) :=
  data.1.1.map (fun x => DomainTableMachine.lookup (x,data.2))

noncomputable def localDomainsComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (DomainTableMachine.encoding (D := D)) localDomains := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime
    FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hd)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding (Finset D))
      (DomainTableMachine.encoding (D := D)) DomainTableMachine.lookup DomainTableMachine.lookupComputableInPolyTime)

def domainTable (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) :
    ScopedTableMachine.ConstraintData (D := Finset D) := (data.1.1,[localDomains data])

noncomputable def domainTableComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (ScopedTableMachine.constraintEncoding (D := Finset D)) domainTable := by
  have hs := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
    (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have ht := MachineComposition.comp localDomainsComputableInPolyTime
    (FoldMachine.singletonComputableInPolyTime (DomainTableMachine.encoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hs ht

noncomputable def templates (w : (Fin m → D) → D)
    (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) : Template D R :=
  (RelationPaletteMachine.classify (domainTable data),
    RelationPaletteMachine.classify (LinearQuotientMachine.constraint w data))

noncomputable def templatesComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (inputEncoding (D := D))
      (ProductMachine.encoding (singletonEncoding (RelationPaletteMachine.Palette (Finset D) R))
        (singletonEncoding (RelationPaletteMachine.Palette (Finset D) R))) (templates w) := by
  have hfirst := MachineComposition.comp (domainTableComputableInPolyTime (D := D))
    (RelationPaletteMachine.classifyComputableInPolyTime (D := Finset D) (R := R))
  have hsecond := MachineComposition.comp (LinearQuotientMachine.constraintComputableInPolyTime w)
    (RelationPaletteMachine.classifyComputableInPolyTime (D := Finset D) (R := R))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hfirst hsecond

noncomputable def prepareConstraint (w : (Fin m → D) → D)
    (dictionary : Template D R → List IndexedPrimeEquationMachine.EquationRecipe)
    (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) : IndexedPrimeEquationMachine.Constraint :=
  (data.1.1,dictionary (templates w data))

noncomputable def prepareConstraintComputableInPolyTime (w : (Fin m → D) → D)
    (dictionary : Template D R → List IndexedPrimeEquationMachine.EquationRecipe) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) IndexedPrimeEquationMachine.constraintEncoding
      (prepareConstraint w dictionary) := by
  have hs := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
    (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  let et := ProductMachine.encoding (singletonEncoding (RelationPaletteMachine.Palette (Finset D) R))
    (singletonEncoding (RelationPaletteMachine.Palette (Finset D) R))
  let er := FoldMachine.listEncoding IndexedPrimeEquationMachine.equationRecipeEncoding
  have hr := MachineComposition.comp (templatesComputableInPolyTime w)
    (FiniteEncodedFunctionMachine.computableInPolyTime et er .separator [] dictionary)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hr

noncomputable def prepare (w : (Fin m → D) → D)
    (dictionary : Template D R → List IndexedPrimeEquationMachine.EquationRecipe)
    (raw : ScopedInstanceMachine.Data (D := D)) : IndexedPrimeEquationMachine.Input :=
  (raw.1,raw.2.2.map (fun c => prepareConstraint w dictionary (c,raw.2.1)))

noncomputable def prepareComputableInPolyTime (w : (Fin m → D) → D)
    (dictionary : Template D R → List IndexedPrimeEquationMachine.EquationRecipe) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) IndexedPrimeEquationMachine.inputEncoding
      (prepare w dictionary) := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hb := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp hb (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp hb (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      IndexedPrimeEquationMachine.constraintEncoding (DomainTableMachine.encoding (D := D))
      (prepareConstraint w dictionary) (prepareConstraintComputableInPolyTime w dictionary))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hm

def nonemptyAt (data : ℕ × List (Finset D)) : Bool := decide (DomainTableMachine.lookup data ≠ ∅)

noncomputable def nonemptyAtComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
      finEncodingBoolBool nonemptyAt :=
  MachineComposition.comp DomainTableMachine.lookupComputableInPolyTime
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun S : Finset D => decide (S≠∅)))

def feasible (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  raw.1.all (fun x => nonemptyAt (x,raw.2.1))

noncomputable def feasibleComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool feasible := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp
    (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
      (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
    (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (ContextBooleanScanMachine.allComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D))
      nonemptyAt nonemptyAtComputableInPolyTime)

noncomputable def write (w : (Fin m → D) → D)
    (dictionary : Template D R → List IndexedPrimeEquationMachine.EquationRecipe) (width : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool × IndexedPrimeEquationMachine.Output :=
  (feasible raw,IndexedPrimeEquationMachine.write width (prepare w dictionary raw))

noncomputable def computableInPolyTime (w : (Fin m → D) → D)
    (dictionary : Template D R → List IndexedPrimeEquationMachine.EquationRecipe) (width : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ProductMachine.encoding finEncodingBoolBool IndexedPrimeEquationMachine.outputEncoding) (write w dictionary width) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator feasibleComputableInPolyTime
    (MachineComposition.comp (prepareComputableInPolyTime w dictionary) (IndexedPrimeEquationMachine.computableInPolyTime width))

end ImpDichotomy.Complexity.LinearEquationTemplateMachine
