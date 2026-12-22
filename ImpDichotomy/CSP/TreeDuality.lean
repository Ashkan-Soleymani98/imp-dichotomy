import ImpDichotomy.CSP.TreeAssignments

/-!
# The nonempty reduction or unsatisfiable-tree alternative

This is the finite constraint-propagation argument of Zhuk Lemma 9.1.
Unlike a bare fixed-point assertion it produces an actual finite tree
formula, with its assignment semantics, when a nonempty one-consistent
reduction does not exist. Nullary constraints are assumed feasible in the
main alternative and have a separate elementary obstruction below.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D] [Fintype D]

/-- The nonemptiness condition suppressed by the usual CSP convention that
each domain is nonempty. It is explicit here, including unused variables. -/
def NonemptyDomains (P : ScopedInstance X D) : Prop :=
  ∀ x ∈ P.vars, (P.domains x).Nonempty

def NullaryFeasible (P : ScopedInstance X D) : Prop :=
  ∀ c ∈ P.constraints, ¬ c.scope.Nonempty → c.table.Nonempty

omit [DecidableEq X] [Fintype D] in
/-- One-consistency together with nonempty domains and feasible nullary
constraints gives an actual admissible tuple in every constraint. -/
theorem admissibleTable_nonempty_of_oneConsistent {P : ScopedInstance X D}
    (hs : P.IsOneConsistent) (hdom : P.NonemptyDomains) (hnull : P.NullaryFeasible)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) :
    (c.admissibleTable P.domains).Nonempty := by
  classical
  by_cases hscope : c.scope.Nonempty
  · obtain ⟨x, hx⟩ := hscope
    obtain ⟨a, ha⟩ := hdom x (P.scopes_subset c hc hx)
    obtain ⟨u, hu, hadm, _⟩ := hs c hc ⟨x, hx⟩ a ha
    exact ⟨u, (c.mem_admissibleTable _ _).mpr ⟨hu, hadm⟩⟩
  · obtain ⟨u, hu⟩ := hnull c hc hscope
    refine ⟨u, (c.mem_admissibleTable _ _).mpr ⟨hu, ?_⟩⟩
    intro x
    exact (hscope ⟨x.val, x.property⟩).elim

omit [DecidableEq X] [DecidableEq D] [Fintype D] in
/-- Every solution rules out a false nullary constraint, regardless of the
number of variables or whether the carrier is empty. -/
theorem nullaryFeasible_of_solution {P : ScopedInstance X D} {φ : P.vars → D}
    (hφ : φ ∈ P.Solutions) : P.NullaryFeasible := by
  intro c hc _
  exact ⟨_, hφ.2 c hc⟩

omit [DecidableEq D] in
/-- Either domain propagation yields a greatest
nonempty one-consistent domain restriction, or a concrete tree has no assignment.
The latter alternative also certifies that no such reduction exists. -/
theorem nonempty_reduction_or_unsatisfiable_tree (P : ScopedInstance X D)
    (top : Domains X D) :
    (∃ F : PropagationFamily P,
      (P.withDomains (F.domains top)).IsOneConsistent ∧
      (P.withDomains (F.domains top)).NonemptyDomains ∧
      (∀ x, F.domains top x ⊆ top x) ∧
      ∀ A : Domains X D, (∀ x, A x ⊆ top x) →
        (P.withDomains A).IsOneConsistent → ∀ x, A x ⊆ F.domains top x)
    ∨ (∃ x ∈ P.vars, ∃ T : PropagationTree P x,
      (¬ ∃ φ : T.Variables → D, T.IsSolution top φ) ∧
      ¬ ∃ A : Domains X D, (∀ y, A y ⊆ top y) ∧
        (P.withDomains A).IsOneConsistent ∧ (P.withDomains A).NonemptyDomains) := by
  classical
  obtain ⟨F, hsub, hs, hmax⟩ := P.exists_greatest_tree_supported_domains top
  by_cases hne : (P.withDomains (F.domains top)).NonemptyDomains
  · exact Or.inl ⟨F, hs, hne, hsub, hmax⟩
  · right
    change ¬ (∀ x ∈ P.vars, (F.domains top x).Nonempty) at hne
    push_neg at hne
    obtain ⟨x, hx, hempty⟩ := hne
    refine ⟨x, hx, F x, ?_, ?_⟩
    · intro hsol
      obtain ⟨a, ha⟩ := ((F x).has_solution_iff top).mp hsol
      exact hempty ⟨a, (PropagationTree.mem_values top _ _).mpr ha⟩
    · rintro ⟨A, hAtop, hA, hAne⟩
      obtain ⟨a, ha⟩ := hAne x hx
      exact hempty ⟨a, hmax A hAtop hA x ha⟩

omit [DecidableEq X] [DecidableEq D] [Fintype D] in
/-- No solution of the original restricted instance can survive a failed
tree. This uses the actual finite copied-variable assignment semantics. -/
theorem unsatisfiable_of_unsatisfiable_tree {P : ScopedInstance X D}
    (top : Domains X D) {x : X} (hx : x ∈ P.vars) (T : PropagationTree P x)
    (hT : ¬ ∃ φ : T.Variables → D, T.IsSolution top φ) :
    ¬ ∃ φ, φ ∈ (P.withDomains top).Solutions := by
  rintro ⟨φ, hφ⟩
  obtain ⟨ψ, hψ, _⟩ := T.solution_of_original hφ hx
  exact hT ⟨ψ, hψ⟩

omit [DecidableEq D] in
/-- The complete propagation alternative retains false nullary constraints
as their own finite unsatisfiable formulas. Thus the empty variable set
and the empty carrier need no exceptional semantic convention. -/
theorem exists_tree_propagation_alternative (P : ScopedInstance X D)
    (top : Domains X D) : ∃ F : PropagationFamily P,
      (∀ x, F.domains top x ⊆ top x) ∧
      (P.withDomains (F.domains top)).IsOneConsistent ∧
      (∀ A : Domains X D, (∀ x, A x ⊆ top x) →
        (P.withDomains A).IsOneConsistent → ∀ x, A x ⊆ F.domains top x) ∧
      (((P.withDomains (F.domains top)).NonemptyDomains ∧ P.NullaryFeasible) ∨
       (∃ x ∈ P.vars, ¬ ∃ φ : (F x).Variables → D, (F x).IsSolution top φ) ∨
       ∃ c ∈ P.constraints, c.scope = ∅ ∧ c.table = ∅) := by
  classical
  obtain ⟨F, hsub, hs, hmax⟩ := P.exists_greatest_tree_supported_domains top
  refine ⟨F, hsub, hs, hmax, ?_⟩
  by_cases hnull : P.NullaryFeasible
  · by_cases hne : (P.withDomains (F.domains top)).NonemptyDomains
    · exact Or.inl ⟨hne, hnull⟩
    · right
      left
      change ¬ (∀ x ∈ P.vars, (F.domains top x).Nonempty) at hne
      push_neg at hne
      obtain ⟨x, hx, hempty⟩ := hne
      refine ⟨x, hx, ?_⟩
      intro hsol
      obtain ⟨a, ha⟩ := ((F x).has_solution_iff top).mp hsol
      exact hempty ⟨a, (PropagationTree.mem_values top _ _).mpr ha⟩
  · right
    right
    change ¬ (∀ c ∈ P.constraints, ¬ c.scope.Nonempty → c.table.Nonempty) at hnull
    push_neg at hnull
    obtain ⟨c, hc, hscope, htable⟩ := hnull
    exact ⟨c, hc, Finset.not_nonempty_iff_eq_empty.mp hscope,
      Finset.not_nonempty_iff_eq_empty.mp htable⟩

end ImpDichotomy.CSP.ScopedInstance
