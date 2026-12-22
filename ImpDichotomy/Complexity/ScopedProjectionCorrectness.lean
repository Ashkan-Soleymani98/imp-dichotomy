import ImpDichotomy.Complexity.MachineScopedProjection

/-! # Exact finite-table semantics of the actual projection writer -/

namespace ImpDichotomy.Complexity.ScopedProjectionMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem newScope_represents (c : CSP.ScopedConstraint (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) (domains : CSP.Domains (Fin n) D) (A : Finset (Fin n)) :
    newScope (raw,(List.ofFn domains,ScopedTableMachine.scopeData A))=ScopedTableMachine.scopeData (c.scope∩A) := by
  rw [newScope,hraw.1,ScopeIntersectionMachine.intersection_canonical]

theorem project_represents (c : CSP.ScopedConstraint (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) (domains : CSP.Domains (Fin n) D) (A : Finset (Fin n)) :
    ScopedTableMachine.Represents (c.project domains A) (project (raw,(List.ofFn domains,ScopedTableMachine.scopeData A))) := by
  have hnew:=newScope_represents c raw hraw domains A
  refine ⟨hnew,?_⟩
  intro out
  change out∈rows (raw,(List.ofFn domains,ScopedTableMachine.scopeData A)) ↔ _
  rw [rows,List.mem_map]
  constructor
  · rintro ⟨values,hvalues,he⟩
    obtain ⟨hvalues,hcheck⟩:=List.mem_filter.mp hvalues
    obtain ⟨a,ha,rfl⟩:=(hraw.2 values).mp hvalues
    have hadm : c.Admissible domains a :=
      (ScopedTableMachine.check_scoped c domains a).mp (by simpa only [admissible,hraw.1] using hcheck)
    refine ⟨fun x => a ⟨x.val,(Finset.mem_inter.mp x.property).1⟩,?_,?_⟩
    · exact (c.mem_project_table domains A _).mpr ⟨a,ha,hadm,fun _ => rfl⟩
    · rw [hraw.1,hnew,ScopedTupleProjectionMachine.project_canonical c.scope (c.scope∩A) Finset.inter_subset_left] at he
      exact he
  · rintro ⟨b,hb,he⟩
    obtain ⟨a,ha,hadm,hab⟩:=(c.mem_project_table domains A b).mp hb
    have hf : (fun x : ↥(c.scope∩A) => a ⟨x.val,(Finset.mem_inter.mp x.property).1⟩)=b := funext hab
    refine ⟨ScopedTableMachine.tupleData c.scope a,List.mem_filter.mpr ⟨(hraw.2 _).mpr ⟨a,ha,rfl⟩,?_⟩,?_⟩
    · simpa only [admissible,hraw.1] using (ScopedTableMachine.check_scoped c domains a).mpr hadm
    · rw [hraw.1,hnew,ScopedTupleProjectionMachine.project_canonical c.scope (c.scope∩A) Finset.inter_subset_left,hf]
      exact he

theorem selected_represents (c : CSP.ScopedConstraint (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) (domains : CSP.Domains (Fin n) D) (A : Finset (Fin n)) :
    selected (raw,(List.ofFn domains,ScopedTableMachine.scopeData A))=decide ((c.scope∩A).Nonempty) := by
  rw [selected,newScope_represents c raw hraw domains A]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,ScopedTableMachine.scopeData,
    List.length_map,finiteScopeEnumeration_length,Finset.card_ne_zero]

theorem constraints_represents (cs : List (CSP.ScopedConstraint (Fin n) D))
    (raw : List (ScopedTableMachine.ConstraintData (D := D)))
    (hraw : List.Forall₂ ScopedTableMachine.Represents cs raw) (domains : CSP.Domains (Fin n) D) (A : Finset (Fin n)) :
    List.Forall₂ ScopedTableMachine.Represents
      (cs.filterMap (fun c => if (c.scope∩A).Nonempty then some (c.project domains A) else none))
      (constraints (raw,(List.ofFn domains,ScopedTableMachine.scopeData A))) := by
  induction hraw with
  | nil => exact .nil
  | @cons c raw cs raws hc hcs ih =>
    have hs:=selected_represents c raw hc domains A
    by_cases hn : (c.scope∩A).Nonempty
    · simpa only [constraints,List.filter_cons,hs,hn,decide_true,if_true,List.map_cons,List.filterMap_cons,List.filterMap_some]
        using List.Forall₂.cons (project_represents c raw hc domains A) ih
    · simpa only [constraints,List.filter_cons,hs,hn,decide_false,Bool.false_eq_true,if_false,List.filterMap_cons]
        using ih

end ImpDichotomy.Complexity.ScopedProjectionMachine
