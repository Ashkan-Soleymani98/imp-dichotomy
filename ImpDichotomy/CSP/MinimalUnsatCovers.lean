import ImpDichotomy.CSP.FiniteExpandedCovers

/-!
# The actual minimum-cover preparation in Zhuk 9.7

Minimize the positive number of unsatisfied members of a finite reduction
family over all finite compatible actual expanded coverings. Natural-number
well ordering works even though copied variable sets are unbounded.
Every further covering which remains unsatisfiable in at least one member
then has exactly the same unsatisfied indices. This is the covering
minimality argument used before simultaneous crucialization in the PC
branch; it does not assume a crucialization or solution-preservation rule.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X I : Type} {A : X → Type} {m k : ℕ} [Fintype I]
    {P : System X A m} {w : ∀ x, (Fin k → A x) → A x}

namespace FiniteExpandedCover

theorem exists_minimal_positive_unsatCount (D : I → ∀ x, Set (A x))
    (seed : FiniteExpandedCover P w) (hseed : 0 < seed.unsatCount D) :
    ∃ C : FiniteExpandedCover P w, 0 < C.unsatCount D ∧
      ∀ R : FiniteExpandedCover P w, 0 < R.unsatCount D → C.unsatCount D ≤ R.unsatCount D := by
  classical
  let attainable : ℕ → Prop := fun N =>
    ∃ C : FiniteExpandedCover P w, 0 < C.unsatCount D ∧ C.unsatCount D = N
  have hex : ∃ N, attainable N := ⟨seed.unsatCount D, seed, hseed, rfl⟩
  obtain ⟨C, hCpos, hCeq⟩ := Nat.find_spec hex
  refine ⟨C, hCpos, ?_⟩
  intro R hRpos
  rw [hCeq]
  exact Nat.find_min' hex ⟨R, hRpos, rfl⟩

theorem unsatIndices_comp_eq_of_minimal
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x))
    (hmin : ∀ R : FiniteExpandedCover P w, 0 < R.unsatCount D → C.unsatCount D ≤ R.unsatCount D)
    (R : FiniteExpandedCover C.system (fun y => w (C.parent y)))
    (hRpos : 0 < (C.comp R).unsatCount D) :
    (C.comp R).unsatIndices D = C.unsatIndices D := by
  apply Finset.eq_of_subset_of_card_le (C.comp_unsatIndices_subset D R)
  exact hmin (C.comp R) hRpos

theorem exists_unsat_rigid_cover (D : I → ∀ x, Set (A x))
    (seed : FiniteExpandedCover P w) (hseed : 0 < seed.unsatCount D) :
    ∃ C : FiniteExpandedCover P w, 0 < C.unsatCount D ∧
      ∀ R : FiniteExpandedCover C.system (fun y => w (C.parent y)),
        0 < (C.comp R).unsatCount D → (C.comp R).unsatIndices D = C.unsatIndices D := by
  obtain ⟨C, hCpos, hCmin⟩ := exists_minimal_positive_unsatCount D seed hseed
  exact ⟨C, hCpos, fun R hR => C.unsatIndices_comp_eq_of_minimal D hCmin R hR⟩

end FiniteExpandedCover

end ImpDichotomy.CSP.Heterogeneous
