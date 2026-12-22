import ImpDichotomy.CSP.Irreducibility

/-! # Actual solutions when no variable occurs in a constraint

Declared but unused variables still require nonempty domains. Every nullary
constraint still requires an actual table row. No ambient inhabitant of the
domain is assumed, including when the variable set itself is empty.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open scoped Classical

variable {X D : Type} [DecidableEq X] [DecidableEq D]

theorem scope_eq_empty_of_no_occurs (P : ScopedInstance X D)
    (hno : ∀ x∈P.vars,¬P.Occurs x) (c : ScopedConstraint X D) (hc : c∈P.constraints) :
    c.scope=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  exact hno x (P.scopes_subset c hc hx) ⟨c,hc,hx⟩

theorem solution_of_no_occurs (P : ScopedInstance X D)
    (hno : ∀ x∈P.vars,¬P.Occurs x)
    (hnull : ∀ c∈P.constraints,c.table.Nonempty)
    (φ : P.vars → D) (hφ : ∀ x,φ x∈P.domains x.val) : φ∈P.Solutions := by
  refine ⟨hφ,?_⟩
  intro c hc
  obtain ⟨t,ht⟩ := hnull c hc
  have hscope := P.scope_eq_empty_of_no_occurs hno c hc
  have heq : (fun x : c.scope => φ ⟨x.val,P.scopes_subset c hc x.property⟩)=t := by
    funext x
    exact False.elim (Finset.notMem_empty x.val (hscope ▸ x.property))
  change (fun x : c.scope => φ ⟨x.val,P.scopes_subset c hc x.property⟩)∈c.table
  rw [heq]
  exact ht

theorem solutions_nonempty_iff_tables_nonempty_of_no_occurs (P : ScopedInstance X D)
    (hno : ∀ x∈P.vars,¬P.Occurs x)
    (hdom : ∀ x∈P.vars,(P.domains x).Nonempty) :
    P.Solutions.Nonempty ↔ ∀ c∈P.constraints,c.table.Nonempty := by
  constructor
  · rintro ⟨φ,hφ⟩ c hc
    exact ⟨_,hφ.2 c hc⟩
  · intro hnull
    have hw : ∀ x : P.vars,∃ a,a∈P.domains x.val := fun x => hdom x.val x.property
    choose value hvalue using hw
    exact ⟨value,P.solution_of_no_occurs hno hnull value hvalue⟩

theorem hasSubdirectSolutions_of_no_occurs (P : ScopedInstance X D)
    (hno : ∀ x∈P.vars,¬P.Occurs x)
    (hdom : ∀ x∈P.vars,(P.domains x).Nonempty)
    (hnull : ∀ c∈P.constraints,c.table.Nonempty) : P.HasSubdirectSolutions := by
  have hw : ∀ x : P.vars,∃ a,a∈P.domains x.val := fun x => hdom x.val x.property
  choose value hvalue using hw
  intro x a ha
  let φ := Function.update value x a
  have hφ : ∀ y,φ y∈P.domains y.val := by
    intro y
    by_cases hy : y=x
    · subst y
      simpa only [φ,Function.update_self] using ha
    · simpa only [φ,Function.update_of_ne hy] using hvalue y
  exact ⟨φ,P.solution_of_no_occurs hno hnull φ hφ,Function.update_self x a value⟩

end ImpDichotomy.CSP.ScopedInstance
