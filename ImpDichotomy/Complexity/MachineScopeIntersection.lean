import ImpDichotomy.Complexity.MachinePartitionAssignedVariables

/-! # Actual canonical scope intersection on binary index lists -/

namespace ImpDichotomy.Complexity.ScopeIntersectionMachine

open Turing Computability MachineComposition

def intersection (data : List ℕ × List ℕ) : List ℕ :=
  FiniteSupportMachine.normalize (data.1.filter (fun x => decide (x∈data.2)))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
      FiniteSupportMachine.encoding intersection := by
  have hp := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  exact MachineComposition.comp (ContextFilterMachine.computableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding
    (fun p : ℕ × List ℕ => decide (p.1∈p.2)) hp) FiniteSupportMachine.normalizeComputableInPolyTime

theorem intersection_canonical {n : ℕ} (S A : Finset (Fin n)) :
    intersection (ScopedTableMachine.scopeData S,ScopedTableMachine.scopeData A)=ScopedTableMachine.scopeData (S∩A) := by
  rw [intersection,FiniteSupportMachine.normalize_eq_sort,PartitionAssignedVariablesMachine.scopeData_eq_natSort (S∩A)]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_filter,PartitionAssignedVariablesMachine.mem_scopeData,decide_eq_true_eq,
    Finset.mem_image,Finset.mem_inter]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,y,hy,hval⟩
    have he : y=x := Fin.ext hval
    exact ⟨x,⟨hx,he ▸ hy⟩,rfl⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,x,hy,rfl⟩

end ImpDichotomy.Complexity.ScopeIntersectionMachine
