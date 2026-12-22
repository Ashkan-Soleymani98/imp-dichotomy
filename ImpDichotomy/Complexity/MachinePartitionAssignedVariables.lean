import ImpDichotomy.Complexity.MachineRootPartitionPropagation
import ImpDichotomy.Complexity.MachinePartitionEdges

/-! # Actual assigned-variable scopes in canonical numbered order -/

namespace ImpDichotomy.Complexity.PartitionAssignedVariablesMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n k t : ℕ}

def selected (data : ℕ × PartitionUpdateMachine.State (D := D) (k := k)) : Bool :=
  (PartitionUpdateMachine.lookup data).isSome

noncomputable def selectedComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (PartitionUpdateMachine.stateEncoding (D := D) (k := k)))
      finEncodingBoolBool selected :=
  MachineComposition.comp (PartitionUpdateMachine.lookupComputableInPolyTime (D := D) (k := k))
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false
      (fun F : Option (FinitePartitionMachine.Code D k) => F.isSome))

def assigned (data : List ℕ × PartitionUpdateMachine.State (D := D) (k := k)) : List ℕ :=
  FiniteSupportMachine.normalize (data.1.filter (fun x => selected (x,data.2)))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding FiniteSupportMachine.encoding (PartitionUpdateMachine.stateEncoding (D := D) (k := k)))
      FiniteSupportMachine.encoding assigned :=
  MachineComposition.comp (ContextFilterMachine.computableInPolyTime finEncodingNatBool
    (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) selected selectedComputableInPolyTime)
    FiniteSupportMachine.normalizeComputableInPolyTime

omit [Fintype D] [DecidableEq D] in
theorem scopeData_eq_sorted (S : Finset (Fin n)) : ScopedTableMachine.scopeData S=(S.sort (·≤·)).map Fin.val := by
  unfold ScopedTableMachine.scopeData finiteScopeEnumeration
  simp only [List.map_map,Function.comp_def]
  exact List.attach_map_val (f := fun x : Fin n => x.val)

omit [Fintype D] [DecidableEq D] in
theorem scopeData_eq_natSort (S : Finset (Fin n)) : ScopedTableMachine.scopeData S=(S.image Fin.val).sort (·≤·) := by
  rw [scopeData_eq_sorted]
  simpa only [Finset.map_eq_image] using Finset.map_sort (·≤·) (·≤·)
    (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ ℕ) S (by intro a _ b _; rfl)

omit [Fintype D] [DecidableEq D] in
theorem mem_scopeData (S : Finset (Fin n)) (i : ℕ) : i∈ScopedTableMachine.scopeData S ↔ ∃x∈S,x.val=i := by
  rw [scopeData_eq_natSort]
  simp only [Finset.mem_sort,Finset.mem_image]

theorem assigned_canonical {domains : CSP.Domains (Fin n) D} (S : Finset (Fin n))
    (H : CSP.PartitionState domains t) (htk : t≤k) :
    assigned (ScopedTableMachine.scopeData S,PartitionUpdateMachine.eraseState H htk)=
      ScopedTableMachine.scopeData (S.filter (fun x => (H x).isSome)) := by
  rw [assigned,FiniteSupportMachine.normalize_eq_sort,scopeData_eq_natSort (S.filter (fun x => (H x).isSome))]
  congr 1
  apply Finset.ext
  intro i
  simp only [List.mem_toFinset,List.mem_filter,mem_scopeData,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hselected⟩
    rw [selected,PartitionUpdateMachine.lookup_erase] at hselected
    exact ⟨x,⟨hx,by simpa only [Option.isSome_map] using hselected⟩,rfl⟩
  · rintro ⟨x,⟨hx,hselected⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rw [selected,PartitionUpdateMachine.lookup_erase]
    simpa only [Option.isSome_map] using hselected

theorem assigned_projection {P : CSP.ScopedInstance (Fin n) D} (H : CSP.PartitionState P.domains t) (htk : t≤k) :
    assigned (ScopedTableMachine.scopeData P.vars,PartitionUpdateMachine.eraseState H htk)=
      ScopedTableMachine.scopeData (P.assignedProjection H).vars := by
  rw [assigned_canonical]
  congr 1
  ext x
  simp only [CSP.ScopedInstance.assignedProjection,CSP.ScopedInstance.project,CSP.ScopedInstance.assignedVariables,
    Finset.mem_inter,Finset.mem_filter,and_self_left]

end ImpDichotomy.Complexity.PartitionAssignedVariablesMachine
