import ImpDichotomy.Algorithm.WitnessSearch
import ImpDichotomy.Reduction.Core

/-!
# Actual singleton constraints for pin lists

Original constraints are relabeled into the fixed singleton expansion, and one
actual singleton constraint is appended for every listed pin. The variable type
is unchanged. Repeated or conflicting pins and nullary original constraints need
no exceptional branch.

The fixed language and symbol numbering inherit the noncomputable
`indexedLanguage` enumeration. Executable symbol numbering and its machine
running time remain separate implementation obligations.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reduction

variable {D X I : Type}

/-- Build a constraint from one of the original typed relation names before
the finite indexed-language enumeration is applied. -/
noncomputable def indexedConstraint [Fintype I] (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D))
    (i : I) (scope : Fin (arity i) → X) : Constraint (indexedLanguage arity table) X := {
  symbol := Fintype.equivFin I i
  scope := fun j => scope (Fin.cast
    (congrArg arity ((Fintype.equivFin I).symm_apply_apply i)) j)
}

theorem tuple_mem_cast_iff (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D))
    {i j : I} (h : i = j) (a : Fin (arity j) → D) :
    (fun x => a (Fin.cast (congrArg arity h) x)) ∈ table i ↔ a ∈ table j := by
  subst j
  rfl

theorem indexedConstraint_satisfied_iff [Fintype I] (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D))
    (i : I) (scope : Fin (arity i) → X) (φ : X → D) :
    (indexedConstraint arity table i scope).Satisfied φ ↔ (φ ∘ scope) ∈ table i :=
  tuple_mem_cast_iff arity table ((Fintype.equivFin I).symm_apply_apply i) (φ ∘ scope)

noncomputable def originalConstraintInExpansion (Γ : Language D) (B : Finset D)
    (c : Constraint Γ X) : Constraint (partialSingletonExpansion Γ B) X :=
  indexedConstraint (partialSymbolArity Γ B) (partialSymbolTable Γ B)
    (Sum.inl c.symbol) c.scope

@[simp]
theorem originalConstraintInExpansion_satisfied_iff (Γ : Language D) (B : Finset D)
    (c : Constraint Γ X) (φ : X → D) :
    (originalConstraintInExpansion Γ B c).Satisfied φ ↔ c.Satisfied φ :=
  indexedConstraint_satisfied_iff (partialSymbolArity Γ B) (partialSymbolTable Γ B)
    (Sum.inl c.symbol) c.scope φ

noncomputable def singletonConstraintInExpansion (Γ : Language D) (B : Finset D)
    (x : X) (b : B) : Constraint (partialSingletonExpansion Γ B) X :=
  indexedConstraint (partialSymbolArity Γ B) (partialSymbolTable Γ B)
    (Sum.inr b) (fun _ => x)

@[simp]
theorem singletonConstraintInExpansion_satisfied_iff (Γ : Language D) (B : Finset D)
    (x : X) (b : B) (φ : X → D) :
    (singletonConstraintInExpansion Γ B x b).Satisfied φ ↔ φ x = b.val := by
  rw [singletonConstraintInExpansion, indexedConstraint_satisfied_iff]
  change (φ ∘ fun _ : Fin 1 => x) ∈ ({fun _ : Fin 1 => b.val} : Finset _) ↔ _
  rw [Finset.mem_singleton]
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext i
    exact h

variable [Fintype D] {Γ : Language D}

/-- Add every pin literally as a unary singleton constraint in the full fixed
singleton language, retaining all original named constraints. -/
noncomputable def pinnedInstance (P : Instance Γ X) (pins : List (X × D)) :
    Instance (partialSingletonExpansion Γ Finset.univ) X := {
  constraints := P.constraints.map (originalConstraintInExpansion Γ Finset.univ) ++
    pins.map (fun p => singletonConstraintInExpansion Γ Finset.univ p.1
      ⟨p.2, Finset.mem_univ _⟩)
}

theorem pinnedInstance_constraints_length (P : Instance Γ X) (pins : List (X × D)) :
    (pinnedInstance P pins).constraints.length = P.constraints.length + pins.length := by
  simp [pinnedInstance]

theorem pinnedInstance_solution_iff (P : Instance Γ X) (pins : List (X × D)) (φ : X → D) :
    φ ∈ (pinnedInstance P pins).Solutions ↔ φ ∈ P.Solutions ∧ ExtendsPins φ pins := by
  constructor
  · intro h
    constructor
    · intro c hc
      apply (originalConstraintInExpansion_satisfied_iff Γ Finset.univ c φ).mp
      apply h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · intro x b hp
      apply (singletonConstraintInExpansion_satisfied_iff Γ Finset.univ x
        ⟨b, Finset.mem_univ _⟩ φ).mp
      apply h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(x, b), hp, rfl⟩)
  · rintro ⟨hP, hpins⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (originalConstraintInExpansion_satisfied_iff Γ Finset.univ c₀ φ).mpr (hP c₀ hc₀)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact (singletonConstraintInExpansion_satisfied_iff Γ Finset.univ p.1
        ⟨p.2, Finset.mem_univ _⟩ φ).mpr (hpins p.1 p.2 hp)

theorem pinnedInstance_solutions (P : Instance Γ X) (pins : List (X × D)) :
    (pinnedInstance P pins).Solutions = P.Solutions ∩ {φ | ExtendsPins φ pins} := by
  ext φ
  exact pinnedInstance_solution_iff P pins φ

theorem pinnedInstance_vanishingIdeal (P : Instance Γ X) (label : D → ℚ)
    (pins : List (X × D)) :
    (pinnedInstance P pins).vanishingIdeal label = pinnedVanishingIdeal P label pins := by
  ext f
  rw [mem_vanishingIdeal, mem_pinnedVanishingIdeal_iff]
  simp only [pinnedInstance_solution_iff, and_imp]

/-- Conflicting pin occurrences make the actual expanded instance unsatisfiable. -/
theorem pinnedInstance_solutions_empty_of_conflict (P : Instance Γ X)
    (pins : List (X × D)) (x : X) (a b : D)
    (ha : (x, a) ∈ pins) (hb : (x, b) ∈ pins) (hab : a ≠ b) :
    (pinnedInstance P pins).Solutions = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro φ hφ
  have hpins := ((pinnedInstance_solution_iff P pins φ).mp hφ).2
  exact hab ((hpins x a ha).symm.trans (hpins x b hb))

end ImpDichotomy.Algorithm
