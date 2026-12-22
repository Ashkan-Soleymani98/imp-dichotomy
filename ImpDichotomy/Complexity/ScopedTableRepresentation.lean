import ImpDichotomy.Complexity.ScopedTupleCorrectness

/-! # Explicit row-list representations of finite scoped tables

Row ordering and repeated rows do not change the represented finite table.
This relation lets actual projection writers preserve the exact source
constraint without asserting that an arbitrary Finset.toList choice is an
executable canonical ordering. Variable scopes retain canonical sorted order.
-/

namespace ImpDichotomy.Complexity.ScopedTableMachine

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def Represents (c : CSP.ScopedConstraint (Fin n) D) (raw : ConstraintData (D := D)) : Prop :=
  raw.1=scopeData c.scope ∧ ∀values,values∈raw.2 ↔ ∃a∈c.table,tupleData c.scope a=values

theorem eraseConstraint_represents (c : CSP.ScopedConstraint (Fin n) D) : Represents c (eraseConstraint c) := by
  refine ⟨rfl,?_⟩
  intro values
  simp only [eraseConstraint,List.mem_map,Finset.mem_toList]

theorem existsTuple_feasible_of_represents (c : CSP.ScopedConstraint (Fin n) D) (raw : ConstraintData (D := D))
    (hraw : Represents c raw) (domains : CSP.Domains (Fin n) D) :
    existsTuple (raw,(List.ofFn domains,[]))=true ↔ ∃a∈c.table,c.Admissible domains a := by
  rw [existsTuple,List.any_eq_true]
  constructor
  · rintro ⟨values,hvalues,hcheck⟩
    obtain ⟨a,ha,rfl⟩:=(hraw.2 values).mp hvalues
    exact ⟨a,ha,(check_scoped c domains a).mp (by simpa only [hraw.1] using hcheck)⟩
  · rintro ⟨a,ha,hadm⟩
    refine ⟨tupleData c.scope a,(hraw.2 _).mpr ⟨a,ha,rfl⟩,?_⟩
    simpa only [hraw.1] using (check_scoped c domains a).mpr hadm

theorem existsTuple_pair_of_represents (c : CSP.ScopedConstraint (Fin n) D) (raw : ConstraintData (D := D))
    (hraw : Represents c raw) (domains : CSP.Domains (Fin n) D) (x y : Fin n) (b e : D) (hxy : x=y → b=e) :
    existsTuple (raw,(List.ofFn domains,[(x.val,b),(y.val,e)]))=true ↔
      ∃a∈c.table,c.Admissible domains a ∧ (∀z : c.scope,z.val=x → a z=b) ∧ (∀z : c.scope,z.val=y → a z=e) := by
  rw [existsTuple,List.any_eq_true]
  constructor
  · rintro ⟨values,hvalues,hcheck⟩
    obtain ⟨a,ha,rfl⟩:=(hraw.2 values).mp hvalues
    exact ⟨a,ha,(check_scoped_pair c domains a x y b e hxy).mp (by simpa only [hraw.1] using hcheck)⟩
  · rintro ⟨a,ha,hadm,hx,hy⟩
    refine ⟨tupleData c.scope a,(hraw.2 _).mpr ⟨a,ha,rfl⟩,?_⟩
    simpa only [hraw.1] using (check_scoped_pair c domains a x y b e hxy).mpr ⟨hadm,hx,hy⟩

end ImpDichotomy.Complexity.ScopedTableMachine
