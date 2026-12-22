import ImpDichotomy.Complexity.MachineConsistencyTuples
import ImpDichotomy.Complexity.MachineFiniteDataLookup
import ImpDichotomy.Complexity.MachineListMembership
import ImpDichotomy.Complexity.MachineRawConstraints

/-! # Genuine finite-table support scans for arc and pair preprocessing

Relation names are binary stack values. Their fixed finite language table
is emitted by the checked finite dictionary compiler. Each emitted tuple is
tested by the actual scoped admissibility program, including repeated scope
positions and any extra requested pins.
-/

namespace ImpDichotomy.Complexity.ArcSupportMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev TupleWords := List (List D)
abbrev tupleEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev tuplesEncoding := FoldMachine.listEncoding (tupleEncoding (D := D))
abbrev Context := List (Finset D) × List (ℕ × D)
def contextEncoding := ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D))
def encoding := ProductMachine.encoding RawConstraintMachine.constraintEncoding (contextEncoding (D := D))

noncomputable def table (Γ : Language D) (r : Fin Γ.relationCount) : TupleWords (D := D) :=
  (Γ.table r).toList.map List.ofFn

noncomputable def tuples (Γ : Language D) (name : ℕ) : TupleWords (D := D) :=
  FiniteDataLookupMachine.lookup (table Γ) [] name

noncomputable def tuplesComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime finEncodingNatBool (tuplesEncoding (D := D)) (tuples Γ) :=
  FiniteDataLookupMachine.computableInPolyTime (tuplesEncoding (D := D)) .separator (table Γ) []

noncomputable def existsTuple (Γ : Language D) (pair : BinaryInput.Unbounded.ConstraintData × Context (D := D)) : Bool :=
  (tuples Γ pair.1.1).any (fun values => ConsistencyTupleMachine.check (values,(pair.1.2,pair.2)))

noncomputable def existsTupleComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (existsTuple Γ) := by
  have hc := productFirstTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (contextEncoding (D := D))
  have hd := productSecondTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (contextEncoding (D := D))
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
  have ht := MachineComposition.comp hn (tuplesComputableInPolyTime Γ)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hd
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hctx
  exact MachineComposition.comp harg
    (ContextBooleanScanMachine.anyComputableInPolyTime (tupleEncoding (D := D)) (ConsistencyTupleMachine.contextEncoding (D := D))
      ConsistencyTupleMachine.check (ConsistencyTupleMachine.computableInPolyTime (D := D)))

def feasibleEncoding := ProductMachine.encoding RawConstraintMachine.constraintEncoding (DomainTableMachine.encoding (D := D))

noncomputable def feasible (Γ : Language D) (pair : BinaryInput.Unbounded.ConstraintData × List (Finset D)) : Bool :=
  existsTuple Γ (pair.1,(pair.2,[]))

noncomputable def feasibleComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (feasibleEncoding (D := D)) finEncodingBoolBool (feasible Γ) := by
  have hc := productFirstTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (DomainTableMachine.encoding (D := D))
  have hz := constantEncodedComputableInPolyTime (feasibleEncoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)) []
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hz)) (existsTupleComputableInPolyTime Γ)

def supportEncoding := ProductMachine.encoding RawConstraintMachine.constraintEncoding
  (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.encoding (D := D))))

noncomputable def supports (Γ : Language D)
    (pair : BinaryInput.Unbounded.ConstraintData × (ℕ × (D × List (Finset D)))) : Bool :=
  if pair.2.1∈pair.1.2 then existsTuple Γ (pair.1,(pair.2.2.2,[(pair.2.1,pair.2.2.1)])) else true

noncomputable def supportsComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (supportEncoding (D := D)) finEncodingBoolBool (supports Γ) := by
  let ev := ProductMachine.encoding finEncodingNatBool
    (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.encoding (D := D)))
  have hc := productFirstTotalComputableInPolyTime RawConstraintMachine.constraintEncoding ev
  have ht := productSecondTotalComputableInPolyTime RawConstraintMachine.constraintEncoding ev
  have hx := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool
    (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.encoding (D := D))))
  have hrest := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool
    (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.encoding (D := D))))
  have hb := MachineComposition.comp hrest (productFirstTotalComputableInPolyTime (singletonEncoding D) (DomainTableMachine.encoding (D := D)))
  have hd := MachineComposition.comp hrest (productSecondTotalComputableInPolyTime (singletonEncoding D) (DomainTableMachine.encoding (D := D)))
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
  have hocc := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hx)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have hpin := fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hb
  have hpins := MachineComposition.comp hpin (FoldMachine.singletonComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hpins)) (existsTupleComputableInPolyTime Γ)
  have h := ConditionalMachine.branchComputableInPolyTime (supportEncoding (D := D)) finEncodingBoolBool .separator hocc htest
    (constantEncodedComputableInPolyTime (supportEncoding (D := D)) finEncodingBoolBool true)
  simpa only [Function.comp_def,supports,ListMembershipMachine.contains,decide_eq_true_eq] using h

omit [Fintype D] [DecidableEq D] in
theorem tuples_name (Γ : Language D) (r : Fin Γ.relationCount) : tuples Γ r.val=table Γ r :=
  FiniteDataLookupMachine.lookup_name (table Γ) [] r

end ImpDichotomy.Complexity.ArcSupportMachine
