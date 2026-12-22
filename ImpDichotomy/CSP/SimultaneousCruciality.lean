import ImpDichotomy.CSP.MinimalUnsatCovers
import ImpDichotomy.CSP.FiniteAllWeakenings

/-!
# Minimum positive unsatisfiability forces simultaneous cruciality

For a minimum-count actual covering, cruciality in one reduction implies
cruciality in every reduction in which that covering is unsatisfiable.
Otherwise its actual finite all-weaker replacement remains unsatisfiable
in one reduction but becomes satisfiable in the crucial one, contradicting
the proved equality of unsatisfied index sets. This is the all-reductions
step required by the PC branch of Zhuk 9.7.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X I : Type} {A : X → Type} [∀ x, Finite (A x)] [Fintype I] {m k : ℕ}
    {P : System X A m} {w : ∀ x, (Fin k → A x) → A x}

theorem FiniteExpandedCover.crucial_all_unsat_of_minimal
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x))
    [∀ j, DecidableEq (C.system.constraint j).Index]
    (hscope : ∀ j, Function.Injective (C.system.constraint j).scope)
    (hmin : ∀ R : FiniteExpandedCover P w, 0 < R.unsatCount D → C.unsatCount D ≤ R.unsatCount D)
    (i : I) (hcr : C.system.IsCrucial (fun y => w (C.parent y)) (fun y => D i (C.parent y))) :
    ∀ j : I, C.system.restrictedSolutions (fun y => D j (C.parent y)) = ∅ →
      C.system.IsCrucial (fun y => w (C.parent y)) (fun y => D j (C.parent y)) := by
  classical
  intro j hj
  refine ⟨hcr.nonempty, ?_⟩
  intro selected
  refine ⟨(hcr.constraint selected).no_dummy, hj, ?_⟩
  by_contra hnone
  obtain ⟨l, Q, hcover, hcompat, hsem⟩ := C.system.exists_allWeaker_cover
    (fun y => w (C.parent y)) C.compatible hscope selected
  let R : FiniteExpandedCover C.system (fun y => w (C.parent y)) := {
    Variables := C.Variables
    finite := C.finite
    parent := id
    count := l
    system := Q
    covering := hcover
    compatible := hcompat
  }
  have hQempty : Q.restrictedSolutions (fun y => D j (C.parent y)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hnone ⟨a, (Eq.to_iff (congrArg (fun S => a ∈ S) hsem)).mp ha.1, ha.2⟩
  have hRpos : 0 < (C.comp R).unsatCount D := by
    apply Finset.card_pos.mpr
    exact ⟨j, ((C.comp R).mem_unsatIndices D j).mpr hQempty⟩
  have heq := C.unsatIndices_comp_eq_of_minimal D hmin R hRpos
  have hi : i ∈ C.unsatIndices D :=
    (C.mem_unsatIndices D i).mpr (hcr.constraint selected).unsatisfiable
  have hiR : i ∈ (C.comp R).unsatIndices D := heq.symm ▸ hi
  have hQzero := ((C.comp R).mem_unsatIndices D i).mp hiR
  obtain ⟨a, haWeak, haD⟩ := (hcr.constraint selected).weakened_solution
  have haQ : a ∈ Q.restrictedSolutions (fun y => D i (C.parent y)) :=
    ⟨(Eq.to_iff (congrArg (fun S => a ∈ S) hsem)).mpr haWeak, haD⟩
  exact (Eq.to_iff (congrArg (fun S => a ∈ S) hQzero)).mp haQ

theorem FiniteExpandedCover.crucial_all_unsat_in_descendant
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x))
    (hmin : ∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D → C.unsatCount D ≤ F.unsatCount D)
    (R : FiniteExpandedCover C.system (fun y => w (C.parent y)))
    [∀ j, DecidableEq (R.system.constraint j).Index]
    (hscope : ∀ j, Function.Injective (R.system.constraint j).scope)
    (i : I) (hcr : R.system.IsCrucial (fun y => w (C.parent (R.parent y)))
      (fun y => D i (C.parent (R.parent y)))) :
    ∀ j : I, R.system.restrictedSolutions (fun y => D j (C.parent (R.parent y))) = ∅ →
      R.system.IsCrucial (fun y => w (C.parent (R.parent y)))
        (fun y => D j (C.parent (R.parent y))) := by
  have hRmin : ∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D →
      (C.comp R).unsatCount D ≤ F.unsatCount D :=
    fun F hF => (C.comp_unsatCount_le D R).trans (hmin F hF)
  exact (C.comp R).crucial_all_unsat_of_minimal D hscope hRmin i hcr

end ImpDichotomy.CSP.Heterogeneous
