import ImpDichotomy.CSP.DoubleCopyScopeInjectivity
import ImpDichotomy.CSP.ParentConstraintSupport

/-!
# One-consistency of each actual double-copy stage

Original supported rows are transported along the displayed parent
equalities.  Every added congruence, stable-cover, or optimal-diagonal
link has the constant row for each value of its common parent domain.
The literal physical scopes are injective, so these rows are coherent.
Nullary feasibility is not silently inferred from one-consistency.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

open Relations

theorem system_oneConsistent_of_tables (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (htables : ∀ r, (P.constraint ((F.componentList root).get r)).relation ⊆ tables r)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D) :
    (system F root hk hcycle tables).IsOneConsistentOn (fun z => D (parent F root z)) := by
  have hraw : ∀ c ∈ constraints F root hk hcycle tables,
      ∀ i : c.Index, ∀ a ∈ D (parent F root (c.scope i)),
        ∃ t ∈ c.relation, (∀ q, t q ∈ D (parent F root (c.scope q))) ∧ t i = a := by
    intro c hc
    simp only [constraints, List.mem_append, or_assoc] at hc
    rcases hc with hc | hc | hc | hc | hc | hc
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
      apply (P.constraint r).renamed_domain_support
        (parent F root) (renameFor F root r) (parent_renameFor F root r) D
      intro i a ha
      obtain ⟨t, ht, _, htD, hti⟩ := hone r i a ha
      exact ⟨t, ht, htD, hti⟩
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
      apply ((P.constraint ((F.componentList root).get r)).withRelation (tables r)).renamed_domain_support
        (parent F root) (rename F root 0) (parent_rename F root 0) D
      intro i a ha
      obtain ⟨t, ht, _, htD, hti⟩ := hone ((F.componentList root).get r) i a ha
      exact ⟨t, htables r ht, htD, hti⟩
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
      exact parentPairConstraint_domain_support _ _ _ _ _ _
        (fun a => ((F.outsideRecords root).get r).2.setoid.refl a) D
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
      exact parentPairConstraint_domain_support _ _ _ _ _ _
        (fun a => ((F.outsideRecords root).get r).2.setoid.refl a) D
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
      exact parentPairConstraint_domain_support _ _ _ _ _ _
        (chosenStableCover_reflexive (F.outsideRecords_irreducible root r)) D
    · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hc
      have href := (F.componentLinks_valid root hk hcycle entry (List.mem_append.mpr (Or.inr he))).1
      exact parentPairConstraint_domain_support _ _ _ _ _ _ href D
  intro j i a ha
  obtain ⟨t, ht, htD, hti⟩ := hraw _ (List.get_mem _ j) i a ha
  exact ⟨t, ht, Constraint.coherentTuple_of_scope_injective _
    (system_scope_injective F root hk hcycle tables hinj j) t, htD, hti⟩

theorem prefixSystem_oneConsistent (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (n : ℕ)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D) :
    (prefixSystem F root hk hcycle n).IsOneConsistentOn (fun z => D (parent F root z)) :=
  system_oneConsistent_of_tables F root hk hcycle _ (coveredTables_include F root _) hinj D hone

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
