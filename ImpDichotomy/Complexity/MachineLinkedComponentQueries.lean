import ImpDichotomy.Complexity.MachinePruneUnusedVariables

/-! # Actual pruned linked-component CSP queries

The domain array is the computed component at every ambient slot; variable
declarations are exactly the occurring names. All original constraint words,
including false nullaries, are retained.
-/

namespace ImpDichotomy.Complexity.LinkedComponentMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

noncomputable def query (data : ScopedInstanceMachine.Data (D := D)×(ℕ×D)) :
    ScopedInstanceMachine.Data (D := D) :=
  (PruneUnusedVariableMachine.activeNames data.1,(component data,data.1.2.2))

noncomputable def queryComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) query := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (NumberedPinMachine.pinEncoding (D := D))
  have hv := MachineComposition.comp hr (PruneUnusedVariableMachine.activeNamesComputableInPolyTime (D := D))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator computableInPolyTime hc)

theorem query_represents (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (root : Fin n) (a : D) (ha : a∈P.domains root) :
    ScopedInstanceMachine.Represents
      (P.pruneUnused.withDomains
        (CSP.ValueComponentPropagation.reachableSets P.valueEdges (CSP.ScopedInstance.componentSeed root a)))
      (query (raw,(root.val,a))) :=
  ⟨PruneUnusedVariableMachine.activeNames_represents P raw hraw,
    component_of_represents P hP raw hraw root a ha,hraw.2.2⟩

end ImpDichotomy.Complexity.LinkedComponentMachine
