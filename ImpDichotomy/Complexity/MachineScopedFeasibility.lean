import ImpDichotomy.Complexity.MachineIrreducibilityFiberInputs

/-! # Actual feasibility and active-empty-domain rejection

Nullary constraints are checked by their supplied tuple tables. Empty domains
are tested on every declared current variable, including unused variables;
ambient variables outside a projected scoped instance are deliberately ignored.
-/

namespace ImpDichotomy.Complexity.ScopedFeasibilityMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def feasibleEncoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
def feasible (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) : Bool :=
  ScopedTableMachine.existsTuple (data.1,(data.2,[]))

noncomputable def feasibleComputableInPolyTime :
    TM2ComputableInPolyTime (feasibleEncoding (D := D)) finEncodingBoolBool feasible := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hn := constantEncodedComputableInPolyTime (feasibleEncoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)) []
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hn)) (ScopedTableMachine.existsTupleComputableInPolyTime (D := D))

def allFeasible (raw : ScopedInstanceMachine.Data (D := D)) : Bool := raw.2.2.all (fun c => feasible (c,raw.2.1))

noncomputable def allFeasibleComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool allFeasible := by
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (ContextBooleanScanMachine.allComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (DomainTableMachine.encoding (D := D)) feasible feasibleComputableInPolyTime)

def emptyAt (data : ℕ × List (Finset D)) : Bool := decide (DomainTableMachine.lookup data=∅)

noncomputable def emptyAtComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D))) finEncodingBoolBool emptyAt :=
  MachineComposition.comp (DomainTableMachine.lookupComputableInPolyTime (D := D))
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun S : Finset D => decide (S=∅)))

def hasEmpty (raw : ScopedInstanceMachine.Data (D := D)) : Bool := raw.1.any (fun x => emptyAt (x,raw.2.1))

noncomputable def hasEmptyComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool hasEmpty := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (ContextBooleanScanMachine.anyComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D)) emptyAt emptyAtComputableInPolyTime)

def rejects (raw : ScopedInstanceMachine.Data (D := D)) : Bool := !allFeasible raw || hasEmpty raw

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool rejects := by
  have hn := MachineComposition.comp (allFeasibleComputableInPolyTime (D := D)) booleanNotComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hasEmptyComputableInPolyTime)
    ContextBooleanScanMachine.orComputableInPolyTime

theorem feasible_canonical (c : CSP.ScopedConstraint (Fin n) D) (domains : CSP.Domains (Fin n) D) :
    feasible (ScopedTableMachine.eraseConstraint c,List.ofFn domains)=decide ((c.admissibleTable domains).Nonempty) := by
  apply Bool.eq_iff_iff.mpr
  rw [feasible,ScopedTableMachine.existsTuple_feasible,decide_eq_true_eq]
  simp only [Finset.Nonempty,CSP.ScopedConstraint.mem_admissibleTable]

theorem allFeasible_canonical (P : CSP.ScopedInstance (Fin n) D) :
    allFeasible (ScopedInstanceMachine.canonical P)=P.constraintsFeasibleCheck := by
  simp only [allFeasible,ScopedInstanceMachine.canonical,List.all_map,Function.comp_def,feasible_canonical,
    CSP.ScopedInstance.constraintsFeasibleCheck]

theorem hasEmpty_canonical (P : CSP.ScopedInstance (Fin n) D) :
    hasEmpty (ScopedInstanceMachine.canonical P)=
      ((finiteScopeEnumeration P.vars).find? (fun x => decide (P.domains x.val=∅))).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasEmpty,ScopedInstanceMachine.canonical,ScopedTableMachine.scopeData,List.any_map,Function.comp_def,
    emptyAt,DomainTableMachine.lookup_ofFn,List.any_eq_true,decide_eq_true_eq,List.find?_isSome]

end ImpDichotomy.Complexity.ScopedFeasibilityMachine
