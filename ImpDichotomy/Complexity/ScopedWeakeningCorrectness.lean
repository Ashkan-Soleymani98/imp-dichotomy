import ImpDichotomy.Complexity.MachineScopedWeakening
import ImpDichotomy.Complexity.ScopedProjectionCorrectness
import ImpDichotomy.Complexity.RelationPaletteCorrectness

/-! # Exact projected-table meaning of the actual weakening comparator -/

namespace ImpDichotomy.Complexity.ScopedWeakeningMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem mem_scopeData (S : Finset (Fin n)) (x : Fin n) :
    x.val∈ScopedTableMachine.scopeData S ↔ x∈S := by
  constructor
  · intro h
    obtain ⟨y,_,hy⟩ := List.mem_map.mp h
    exact (Fin.ext hy : y.val=x) ▸ y.property
  · intro h
    exact List.mem_map.mpr ⟨⟨x,h⟩,finiteScopeEnumeration_complete S ⟨x,h⟩,rfl⟩

theorem scopeData_subset_iff (S T : Finset (Fin n)) :
    (∀x∈ScopedTableMachine.scopeData S,x∈ScopedTableMachine.scopeData T) ↔ S⊆T := by
  constructor
  · intro h x hx
    exact (mem_scopeData T x).mp (h x.val ((mem_scopeData S x).mpr hx))
  · intro h x hx
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    rw [←hi]
    exact (mem_scopeData T i.val).mpr (h i.property)

theorem weaker_represents (small large : CSP.ScopedConstraint (Fin n) D)
    (rawSmall rawLarge : ScopedTableMachine.ConstraintData (D := D))
    (hs : ScopedTableMachine.Represents small rawSmall) (hl : ScopedTableMachine.Represents large rawLarge)
    (domains : CSP.Domains (Fin n) D) :
    weaker (rawSmall,(rawLarge,List.ofFn domains))=true ↔
      small.scope⊆large.scope ∧
      ∀row∈(large.project domains small.scope).table,
        ∃candidate∈small.table,ScopedTableMachine.tupleData small.scope candidate=
          ScopedTableMachine.tupleData (large.project domains small.scope).scope row := by
  have hp := ScopedProjectionMachine.project_represents large rawLarge hl domains small.scope
  rw [weaker_eq_true]
  constructor
  · rintro ⟨hscope,hrows⟩
    refine ⟨(scopeData_subset_iff small.scope large.scope).mp ?_,?_⟩
    · simpa only [hs.1,hl.1] using hscope
    · intro row hrow
      have hm : ScopedTableMachine.tupleData (large.project domains small.scope).scope row∈
          ScopedProjectionMachine.rows (rawLarge,(List.ofFn domains,rawSmall.1)) := by
        rw [hs.1]
        exact (hp.2 _).mpr ⟨row,hrow,rfl⟩
      exact (hs.2 _).mp (hrows _ hm)
  · rintro ⟨hscope,hrows⟩
    refine ⟨?_,?_⟩
    · rw [hs.1,hl.1]
      exact (scopeData_subset_iff small.scope large.scope).mpr hscope
    · intro values hvalues
      rw [hs.1] at hvalues
      obtain ⟨row,hrow,heq⟩ := (hp.2 values).mp hvalues
      obtain ⟨candidate,hcandidate,hceq⟩ := hrows row hrow
      exact (hs.2 values).mpr ⟨candidate,hcandidate,hceq.trans heq⟩

theorem tupleData_injective (S : Finset (Fin n)) (a b : S→D)
    (h : ScopedTableMachine.tupleData S a=ScopedTableMachine.tupleData S b) : a=b := by
  have hh : List.ofFn (fun i => a ((finiteScopeIndex S).symm i))=
      List.ofFn (fun i => b ((finiteScopeIndex S).symm i)) := by
    simpa only [RelationPaletteMachine.tupleData_eq_ofFn] using h
  have hf := List.ofFn_injective hh
  funext i
  simpa only [Equiv.symm_apply_apply] using congrFun hf (finiteScopeIndex S i)

end ImpDichotomy.Complexity.ScopedWeakeningMachine
