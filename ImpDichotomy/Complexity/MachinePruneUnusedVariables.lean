import ImpDichotomy.Complexity.MachineLinkedComponents
import ImpDichotomy.Complexity.ScopedPaletteCorrectness
import ImpDichotomy.CSP.InactiveVariablePruning

/-! # Actual active-variable declarations with every original constraint retained -/

namespace ImpDichotomy.Complexity.PruneUnusedVariableMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def activeNames (raw : ScopedInstanceMachine.Data (D := D)) : List ℕ :=
  FiniteSupportMachine.normalize (raw.2.2.flatMap Prod.fst)

noncomputable def activeNamesComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) FiniteSupportMachine.encoding activeNames := by
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hs := MachineComposition.comp hc (ListFlattenMachine.flatMapComputableInPolyTime
    (ScopedTableMachine.constraintEncoding (D := D)) finEncodingNatBool Prod.fst
    (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D))))
  exact MachineComposition.comp hs FiniteSupportMachine.normalizeComputableInPolyTime

def prune (raw : ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  (activeNames raw,raw.2)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) prune :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator activeNamesComputableInPolyTime
    (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
      (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))

theorem scopeData_toFinset (S : Finset (Fin n)) :
    (ScopedTableMachine.scopeData S).toFinset=S.image Fin.val := by
  ext i
  simp only [List.mem_toFinset,PartitionAssignedVariablesMachine.mem_scopeData,Finset.mem_image]

theorem scopes_toFinset (cs : List (CSP.ScopedConstraint (Fin n) D))
    (raws : List (ScopedTableMachine.ConstraintData (D := D)))
    (hraws : List.Forall₂ ScopedTableMachine.Represents cs raws) :
    (raws.flatMap Prod.fst).toFinset=(cs.foldr
      (fun (c : CSP.ScopedConstraint (Fin n) D) (rest : Finset (Fin n)) => c.scope∪rest) ∅).image Fin.val := by
  induction hraws with
  | nil => simp
  | @cons c raw cs raws hhead htail ih =>
    simp only [List.flatMap_cons,List.toFinset_append,hhead.1,scopeData_toFinset,
      List.foldr_cons,Finset.image_union,ih]

theorem activeNames_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    activeNames raw=ScopedTableMachine.scopeData P.activeVariables := by
  rw [activeNames,FiniteSupportMachine.normalize_eq_sort,scopes_toFinset P.constraints raw.2.2 hraw.2.2]
  exact (PartitionAssignedVariablesMachine.scopeData_eq_natSort P.activeVariables).symm

theorem prune_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ScopedInstanceMachine.Represents P.pruneUnused (prune raw) :=
  ⟨activeNames_represents P raw hraw,hraw.2⟩

end ImpDichotomy.Complexity.PruneUnusedVariableMachine
