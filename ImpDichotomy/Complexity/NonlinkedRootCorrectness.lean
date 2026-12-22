import ImpDichotomy.Complexity.MachineNonlinkedRoot

/-! # The machine selects an actual occurring nonlinked root or proves linkedness -/

namespace ImpDichotomy.Complexity.NonlinkedRootMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

private theorem first_false_iff (xs : List (Bool×ℕ)) :
    (FindFirstMachine.select Prod.fst (false,0) xs).1=false ↔ ∀a∈xs,a.1=false := by
  induction xs with
  | nil => simp [FindFirstMachine.select]
  | cons a xs ih => cases h : a.1 <;> simp [FindFirstMachine.select,h,ih]

private theorem first_true_spec (xs : List (Bool×ℕ))
    (h : (FindFirstMachine.select Prod.fst (false,0) xs).1=true) :
    (FindFirstMachine.select Prod.fst (false,0) xs).2∈xs ∧
      (FindFirstMachine.select Prod.fst (false,0) xs).2.1=true := by
  induction xs with
  | nil => simp [FindFirstMachine.select] at h
  | cons a xs ih =>
    cases ha : a.1
    · simp only [FindFirstMachine.select,ha,Bool.false_eq_true,if_false] at h ⊢
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    · simp only [FindFirstMachine.select,ha,if_true]
      exact ⟨List.mem_cons_self,True.intro⟩

theorem hasMissing_represents (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (root : Fin n) :
    hasMissing (root.val,raw)=true ↔
      ∃a∈P.domains root,∃b∈P.domains root,¬P.ValueConnected (root,a) (root,b) := by
  have hd : domainAt (root.val,raw)=P.domains root := by
    simp only [domainAt,hraw.2.1,DomainTableMachine.lookup_ofFn]
  rw [hasMissing_spec,hd]
  constructor
  · rintro ⟨a,ha,b,hb,hmiss⟩
    exact ⟨a,ha,b,hb,fun h => hmiss ((LinkedComponentMachine.mem_component P hP raw hraw root root a b ha).mpr h)⟩
  · rintro ⟨a,ha,b,hb,hmiss⟩
    exact ⟨a,ha,b,hb,fun h => hmiss ((LinkedComponentMachine.mem_component P hP raw hraw root root a b ha).mp h)⟩

theorem select_true_spec (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (select raw).1=true) :
    ∃root : Fin n,P.Occurs root ∧ (select raw).2=root.val ∧
      ∃a∈P.domains root,∃b∈P.domains root,¬P.ValueConnected (root,a) (root,b) := by
  obtain ⟨hm,hflag⟩ := first_true_spec (entries raw) h
  obtain ⟨x,hx,heq⟩ := List.mem_map.mp hm
  have hname : (select raw).2=x := (congrArg Prod.snd heq).symm
  have hmissing : hasMissing (x,raw)=true := by
    rw [←heq] at hflag
    exact hflag
  rw [PruneUnusedVariableMachine.activeNames_represents P raw hraw] at hx
  obtain ⟨root,hroot,hxroot⟩ := (PartitionAssignedVariablesMachine.mem_scopeData P.activeVariables x).mp hx
  refine ⟨root,(P.mem_activeVariables root).mp hroot,hname.trans hxroot.symm,?_⟩
  apply (hasMissing_represents P hP raw hraw root).mp
  rwa [hxroot]

theorem select_false_iff_linked (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (select raw).1=false ↔ P.IsLinked := by
  classical
  change (FindFirstMachine.select Prod.fst (false,0) (entries raw)).1=false ↔ _
  rw [first_false_iff]
  simp only [entries,List.forall_mem_map,entry]
  constructor
  · intro h root hroot a ha b hb
    by_contra hmiss
    have hx : root.val∈PruneUnusedVariableMachine.activeNames raw := by
      rw [PruneUnusedVariableMachine.activeNames_represents P raw hraw]
      exact (PartitionAssignedVariablesMachine.mem_scopeData P.activeVariables root.val).mpr
        ⟨root,(P.mem_activeVariables root).mpr hroot,rfl⟩
    have ht := (hasMissing_represents P hP raw hraw root).mpr ⟨a,ha,b,hb,hmiss⟩
    rw [h root.val hx] at ht
    cases ht
  · intro h x hx
    apply Bool.eq_false_iff.mpr
    intro hmiss
    rw [PruneUnusedVariableMachine.activeNames_represents P raw hraw] at hx
    obtain ⟨root,hroot,hxroot⟩ := (PartitionAssignedVariablesMachine.mem_scopeData P.activeVariables x).mp hx
    rw [←hxroot] at hmiss
    obtain ⟨a,ha,b,hb,hnot⟩ := (hasMissing_represents P hP raw hraw root).mp hmiss
    exact hnot (h root ((P.mem_activeVariables root).mp hroot) a ha b hb)

end ImpDichotomy.Complexity.NonlinkedRootMachine
