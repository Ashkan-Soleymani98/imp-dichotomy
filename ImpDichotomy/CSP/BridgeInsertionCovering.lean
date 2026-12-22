import ImpDichotomy.CSP.BridgeInsertionSystems
import ImpDichotomy.CSP.ReflexiveBridges

/-! # Compatibility and actual expanded covering of the inserted gadget -/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}

theorem original_parent_case (hinj : ∀ j, Function.Injective (P.constraint j).scope) (j : Fin m) :
    Function.Injective ((originalConstraint P selected i j).pushForward (parent P selected i)).scope ∧
      ((originalConstraint P selected i j).pushForward (parent P selected i)).WeakerOrEquivalent
        (P.constraint j) := by
  by_cases hj : j = selected
  · subst j
    rw [originalConstraint, if_pos rfl]
    constructor
    · rw [Constraint.renamed_parent_scope_eq]
      exact hinj _
    · exact (P.constraint selected).renamed_parent_weakerEquivalent _ _ _
  · rw [originalConstraint, if_neg hj]
    constructor
    · rw [Constraint.renamed_parent_scope_eq]
      exact hinj _
    · exact (P.constraint j).renamed_parent_weakerEquivalent _ _ _

theorem original_compatible (hP : ∀ j, (P.constraint j).Compatible w) (j : Fin m) :
    (originalConstraint P selected i j).Compatible (fun z => w (parent P selected i z)) := by
  unfold originalConstraint
  split_ifs
  · exact (P.constraint selected).renamed_compatible _ _ _ w (hP selected)
  · exact (P.constraint j).renamed_compatible _ _ _ w (hP j)

theorem open_compatible (hP : ∀ j, (P.constraint j).Compatible w) (hB : IsBridge c c B) :
    ∀ j, ((openSystem P selected i B).constraint j).Compatible (fun z => w (parent P selected i z)) := by
  apply ConstraintList.compatible
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact original_compatible P selected i hP j
  · rw [List.mem_singleton] at hd
    subst d
    exact parentQuadConstraint_compatible _ _ _ _ _ _ _ _ _ _ w hB.compatible

theorem full_compatible (hP : ∀ j, (P.constraint j).Compatible w) (hB : IsBridge c c B) :
    ∀ j, ((fullSystem P selected i B (congruencePairs c)).constraint j).Compatible
      (fun z => w (parent P selected i z)) := by
  apply ConstraintList.compatible
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
    exact open_compatible P selected i hP hB j
  · rw [List.mem_singleton] at hd
    subst d
    exact parentPairConstraint_compatible _ _ _ _ _ _ w (congruencePairs_compatible c)

theorem open_expanded (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (href : BridgeReflexive B) : ExpandedCovering P (parent P selected i) (openSystem P selected i B) := by
  constructor
  intro j
  have hd := List.get_mem (openConstraints P selected i B) j
  change _ ∨ _
  change ((openSystem P selected i B).constraint j) ∈ openConstraints P selected i B at hd
  generalize heq : (openSystem P selected i B).constraint j = d at hd ⊢
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hd
    have h := original_parent_case P selected i hinj q
    exact Or.inl ⟨h.1, q, h.2⟩
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact Or.inr (parentQuadConstraint_reflexive_branch _ _ _ _ _ _ _ _ _ _ href)

theorem full_expanded (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (href : BridgeReflexive B) :
    ExpandedCovering P (parent P selected i) (fullSystem P selected i B (congruencePairs c)) := by
  constructor
  intro j
  have hd := List.get_mem (fullConstraints P selected i B (congruencePairs c)) j
  change _ ∨ _
  change ((fullSystem P selected i B (congruencePairs c)).constraint j) ∈
    fullConstraints P selected i B (congruencePairs c) at hd
  generalize heq : (fullSystem P selected i B (congruencePairs c)).constraint j = d at hd ⊢
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hd
      have h := original_parent_case P selected i hinj q
      exact Or.inl ⟨h.1, q, h.2⟩
    · rw [List.mem_singleton] at hd
      rw [hd]
      exact Or.inr (parentQuadConstraint_reflexive_branch _ _ _ _ _ _ _ _ _ _ href)
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact Or.inr (parentPairConstraint_reflexive_branch _ _ _ _ _ _
      (R := congruencePairs c) (fun a => c.setoid.refl a))

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
