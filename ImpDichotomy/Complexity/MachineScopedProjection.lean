import ImpDichotomy.Complexity.MachineScopedTupleProjection
import ImpDichotomy.Complexity.ScopedTableRepresentation

/-! # Actual projection of supplied scoped constraints

Rows are first checked against the current domains and repeated-coordinate
requirements, then projected through actual coordinate lookups. Disjoint and
nullary scopes are dropped exactly at the scoped-instance projection stage.
Projected row lists may repeat rows; they represent precisely the source
finite image table without requiring an arbitrary Finset.toList ordering.
-/

namespace ImpDichotomy.Complexity.ScopedProjectionMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

def tupleContextEncoding := ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D))
def admissibleEncoding := ProductMachine.encoding (ScopedTableMachine.tupleEncoding (D := D)) (tupleContextEncoding (D := D))

def admissible (data : List D × (List ℕ × List (Finset D))) : Bool :=
  ConsistencyTupleMachine.check (data.1,(data.2.1,(data.2.2,[])))

noncomputable def admissibleComputableInPolyTime :
    TM2ComputableInPolyTime (admissibleEncoding (D := D)) finEncodingBoolBool admissible := by
  have hv := productFirstTotalComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) (tupleContextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) (tupleContextEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
  have hd := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
  have hnil := constantEncodedComputableInPolyTime (admissibleEncoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)) []
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hnil))) (ConsistencyTupleMachine.computableInPolyTime (D := D))

def contextEncoding := ProductMachine.encoding (DomainTableMachine.encoding (D := D)) FiniteSupportMachine.encoding
def encoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D))

def newScope (data : ScopedTableMachine.ConstraintData (D := D) × (List (Finset D) × List ℕ)) : List ℕ :=
  ScopeIntersectionMachine.intersection (data.1.1,data.2.2)

noncomputable def newScopeComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) FiniteSupportMachine.encoding newScope := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have ha := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) FiniteSupportMachine.encoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs ha) ScopeIntersectionMachine.computableInPolyTime

def rows (data : ScopedTableMachine.ConstraintData (D := D) × (List (Finset D) × List ℕ)) : List (List D) :=
  (data.1.2.filter (fun values => admissible (values,(data.1.1,data.2.1)))).map
    (fun values => ScopedTupleProjectionMachine.project (values,(data.1.1,newScope data)))

noncomputable def rowsComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedTableMachine.tableEncoding (D := D)) rows := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have htable := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) FiniteSupportMachine.encoding)
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htable
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hd))
    (ContextFilterMachine.computableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) (tupleContextEncoding (D := D))
      admissible admissibleComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (newScopeComputableInPolyTime (D := D))))
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D))
      (ScopedTableMachine.tupleEncoding (D := D)) (ProductMachine.encoding FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
      ScopedTupleProjectionMachine.project (ScopedTupleProjectionMachine.computableInPolyTime (D := D)))

def project (data : ScopedTableMachine.ConstraintData (D := D) × (List (Finset D) × List ℕ)) : ScopedTableMachine.ConstraintData (D := D) :=
  (newScope data,rows data)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedTableMachine.constraintEncoding (D := D)) project :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator newScopeComputableInPolyTime rowsComputableInPolyTime

def selected (data : ScopedTableMachine.ConstraintData (D := D) × (List (Finset D) × List ℕ)) : Bool :=
  !decide ((newScope data).length=0)

noncomputable def selectedComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool selected := by
  have hn := MachineComposition.comp (newScopeComputableInPolyTime (D := D)) (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hz := constantEncodedComputableInPolyTime (encoding (D := D)) finEncodingNatBool 0
  exact MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hz)
    natEqualityComputableInPolyTime) booleanNotComputableInPolyTime

def constraintsEncoding := FoldMachine.listEncoding (ScopedTableMachine.constraintEncoding (D := D))
def listInputEncoding := ProductMachine.encoding (constraintsEncoding (D := D)) (contextEncoding (D := D))

def constraints (data : List (ScopedTableMachine.ConstraintData (D := D)) × (List (Finset D) × List ℕ)) :
    List (ScopedTableMachine.ConstraintData (D := D)) :=
  (data.1.filter (fun c => selected (c,data.2))).map (fun c => project (c,data.2))

noncomputable def constraintsComputableInPolyTime :
    TM2ComputableInPolyTime (listInputEncoding (D := D)) (constraintsEncoding (D := D)) constraints := by
  have hf := ContextFilterMachine.computableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D))
    selected selectedComputableInPolyTime
  have hc := productSecondTotalComputableInPolyTime (constraintsEncoding (D := D)) (contextEncoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hc)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (ScopedTableMachine.constraintEncoding (D := D)) (contextEncoding (D := D)) project computableInPolyTime)

end ImpDichotomy.Complexity.ScopedProjectionMachine
