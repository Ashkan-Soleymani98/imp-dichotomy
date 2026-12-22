import ImpDichotomy.CSP.ConstraintSemantics

/-!
# Realizing raw tuples and detecting genuine scope variables

On injective scopes every typed relation tuple extends to an actual
assignment.  The only extra requirement is nonemptiness of the unused
variable carriers, stated explicitly.  Thus strict table weakenings are
strict actual predicate weakenings, and a predicate equivalent to a
constraint without dummy coordinates must mention all its variables.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra

variable {X : Type} {A : X → Type} {k : ℕ}

/-- Realize a typed local tuple without assuming any finiteness of the
ambient variable set. -/
theorem exists_assignment_realizing [∀ x, Nonempty (A x)]
    (c : Constraint X A) (hinj : Function.Injective c.scope) (t : ∀ i, A (c.scope i)) :
    ∃ a : ∀ x, A x, ∀ i, a (c.scope i) = t i := by
  classical
  have hvalue : ∀ x, ∃ v : A x, ∀ i, ∀ hi : c.scope i = x, castValue hi (t i) = v := by
    intro x
    by_cases hx : ∃ i, c.scope i = x
    · obtain ⟨i, hi⟩ := hx
      refine ⟨castValue hi (t i), ?_⟩
      intro j hj
      have hji := hinj (hj.trans hi.symm)
      subst j
      rfl
    · exact ⟨Classical.choice (inferInstance : Nonempty (A x)),
        fun i hi => (hx ⟨i, hi⟩).elim⟩
  choose a ha using hvalue
  exact ⟨a, fun i => (ha (c.scope i) i rfl).symm⟩

theorem satisfies_congr_on_scope (c : Constraint X A) {a b : ∀ x, A x}
    (hab : ∀ i, a (c.scope i) = b (c.scope i)) : c.Satisfies a ↔ c.Satisfies b := by
  change (fun i => a (c.scope i)) ∈ c.relation ↔ (fun i => b (c.scope i)) ∈ c.relation
  rw [funext hab]

theorem withRelation_weakerThan_of_strict [∀ x, Nonempty (A x)]
    (c : Constraint X A) (hinj : Function.Injective c.scope)
    {S : Set (∀ i, A (c.scope i))} (hstrict : c.relation ⊂ S) :
    (c.withRelation S).WeakerThan c := by
  refine ⟨⟨Set.Subset.refl _, fun _ ha => hstrict.le ha⟩, ?_⟩
  intro hreverse
  obtain ⟨t, htS, htR⟩ := Set.exists_of_ssubset hstrict
  obtain ⟨a, ha⟩ := c.exists_assignment_realizing hinj t
  have heq : (fun i => a (c.scope i)) = t := funext ha
  have hSat : (c.withRelation S).Satisfies a := by
    change (fun i => a (c.scope i)) ∈ S
    rwa [heq]
  exact htR (heq ▸ hreverse hSat)

/-- If an equivalent predicate omitted a genuine variable of an injective
scope, changing that variable alone would contradict equivalence. -/
theorem scopeVariables_subset_of_equivalent_noDummy [∀ x, Nonempty (A x)]
    (c d : Constraint X A) [DecidableEq c.Index] (hinj : Function.Injective c.scope)
    (hno : Relations.NoDummy c.relation) (heq : c.SemanticallyEquivalent d) :
    c.scopeVariables ⊆ d.scopeVariables := by
  classical
  rintro x ⟨i, rfl⟩
  by_contra hmissing
  obtain ⟨t, ht, b, htb⟩ := hno i
  obtain ⟨a, ha⟩ := c.exists_assignment_realizing hinj t
  let a' := Function.update a (c.scope i) b
  have hrestriction : (fun j => a' (c.scope j)) = Function.update t i b := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [a', Function.update_self]
    · have hscope : c.scope j ≠ c.scope i := fun h => hji (hinj h)
      rw [show a' (c.scope j) = a (c.scope j) from Function.update_of_ne hscope _ _, ha j,
        Function.update_of_ne hji]
  have hc' : c.Satisfies a' := by
    change (fun j => a' (c.scope j)) ∈ c.relation
    rwa [hrestriction]
  have hd' : d.Satisfies a' := (Eq.to_iff (congrArg (fun R => a' ∈ R) heq)).mp hc'
  have hscopeSame : ∀ j : d.Index, a' (d.scope j) = a (d.scope j) := by
    intro j
    apply Function.update_of_ne
    intro h
    exact hmissing ⟨j, h⟩
  have hd : d.Satisfies a := (d.satisfies_congr_on_scope hscopeSame).mp hd'
  have hc : c.Satisfies a := (Eq.to_iff (congrArg (fun R => a ∈ R) heq)).mpr hd
  have heqRestriction : (fun j => a (c.scope j)) = t := funext ha
  exact ht (heqRestriction ▸ hc)

/-- Equivalent normalized constraints have exactly the same set of actual
scope variables, even if their argument types/orderings differ. -/
theorem scopeVariables_eq_of_weaker_equivalent_noDummy [∀ x, Nonempty (A x)]
    (c d : Constraint X A) [DecidableEq c.Index] (hinj : Function.Injective c.scope)
    (hno : Relations.NoDummy c.relation) (hweak : d.WeakerOrEquivalent c)
    (heq : d.SemanticallyEquivalent c) : c.scopeVariables = d.scopeVariables :=
  Set.Subset.antisymm (c.scopeVariables_subset_of_equivalent_noDummy d hinj hno heq.symm) hweak.1

end ImpDichotomy.CSP.Heterogeneous.Constraint
