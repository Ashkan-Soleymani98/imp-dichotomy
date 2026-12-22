import ImpDichotomy.CSP.CertifiedGuardedOpenWitnesses
import ImpDichotomy.CSP.FiniteAbsorbingRepairs

/-!
# Certified original-assignment open repairs for absorber and center reductions

The actual after-cover tuple is key whenever it is not an original row:
literal leastness of the selected table cover proves this for that tuple.
The original-block/fork-quotient repair theorem then returns a value in
the specified absorbing or central domain. The exact old assignment is
retained in the resulting certified open witness.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q,DecidableEq (P.constraint q).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem after_assignment_selected_key_of_not_original
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (a : ∀ y,A (parent F root y))
    (ha : a∈(prefixSystem F root hk hcycle (r.val+1)).Solutions)
    (hnot : (fun q => a ((selectedConstraint F root hk hcycle r).scope q))∉
      (selectedConstraint F root hk hcycle r).relation) :
    IsKeyTuple (selectedConstraint F root hk hcycle r).relation
      (fun q => a ((selectedConstraint F root hk hcycle r).scope q)) := by
  rw [selectedConstraint_eq] at hnot ⊢
  have hcover : (fun q => a ((copiedConstraint F root (prefixTables F root r.val) r).scope q))∈
      (copiedConstraint F root (prefixTables F root (r.val+1)) r).relation := by
    have h := ha (copiedPosition F root hk hcycle (prefixTables F root (r.val+1)) r)
    unfold prefixSystem at h
    rw [constraint_copiedPosition] at h
    exact h
  exact keyTuple_of_mem_least_extension
    (fun q => w (parent F root ((copiedConstraint F root (prefixTables F root r.val) r).scope q)))
    (copied_selected_critical F root r).meet_irreducible.closed
    (copied_selected_cover_least F root r) hcover hnot

theorem after_assignment_selected_key_of_before_empty
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (D : ∀ x,Set (A x))
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions (fun y => D (parent F root y))=∅)
    (a : ∀ y,A (parent F root y))
    (ha : a∈(prefixSystem F root hk hcycle (r.val+1)).Solutions)
    (haD : ∀ y,a y∈D (parent F root y)) :
    IsKeyTuple (selectedConstraint F root hk hcycle r).relation
      (fun q => a ((selectedConstraint F root hk hcycle r).scope q)) := by
  apply after_assignment_selected_key_of_not_original F root hk hcycle r a ha
  intro hrow
  have hsol : a∈(prefixSystem F root hk hcycle r.val).Solutions := by
    intro s
    by_cases hs : s=copiedPosition F root hk hcycle (prefixTables F root r.val) r
    · subst s
      exact hrow
    · exact before_other_satisfied_of_after F root hk hcycle r a ha s hs
  have hmem : a∈(prefixSystem F root hk hcycle r.val).restrictedSolutions (fun y => D (parent F root y)) :=
    ⟨hsol,haD⟩
  rw [hbefore] at hmem
  exact Set.notMem_empty a hmem

theorem exists_certified_open_of_absorber_arity_three_le
    (root : Fin m) (hk : 3≤k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (D : ∀ x,Set (A x))
    (hw : ∀ x,IsSpecialWeakNearUnanimity (w x))
    (hcard : 3≤Fintype.card (selectedConstraint F root (by omega) hcycle r).Index)
    (hD : Absorbs (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)))
      Set.univ (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions (fun y => D (parent F root y))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i D) := by
  obtain ⟨a,ha,haD⟩ := hafter
  apply certifiedOpenWitness_of_repair F root (by omega) hcycle r i hinj D a ha haD
  exact finite_key_fixed_repair_of_absorber
    (fun q => w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope q)))
    (fun q => hw _) hk hcard
    (selectedConstraint_critical F root (by omega) hcycle r).meet_irreducible.closed
    (selectedConstraint_subdirect F root (by omega) hcycle r)
    (fun q => selectedConstraint_rectangular F root (by omega) hcycle r q)
    (selectedConstraint_critical F root (by omega) hcycle r).no_dummy
    (fun q => a ((selectedConstraint F root (by omega) hcycle r).scope q))
    (after_assignment_selected_key_of_before_empty F root (by omega) hcycle r D hbefore a ha haD)
    i (haD _) hD (chosenStableCover_stable (selectedFork_irreducible F root (by omega) hcycle r i))
    (after_assignment_coordinateExtension F root (by omega) hcycle r i hinj a ha)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
