import ImpDichotomy.CSP.ProjectedForkGrowth
import ImpDichotomy.CSP.SplitCommonVariable

/-!
# The binary-arity inference in Zhuk 9.13, Case 1

A third coordinate of a critical relation strictly enlarges the endpoint
fork under binary projection.  Consequently, if the actual projected fork
is contained in the original one, there are precisely the two endpoints.
Subdirectness and properness supply the second endpoint when one is fixed.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]
  {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}

theorem IsCritical.two_coordinates_of_projectedFork_le [Finite (∀ i, A i)]
    (hR : IsCritical w R) {i j : I} (hij : i ≠ j) (hrect : RectangularAt R i)
    (hle : binaryLeftFork (binaryProjection R i j) ⊆ coordinateFork R i) :
    ∀ q : I, q = i ∨ q = j := by
  intro q
  by_contra h
  push_neg at h
  have hstrict := hR.coordinateFork_ssubset_binaryLeftFork hij h.1.symm h.2.symm hrect
  exact hstrict.ne (Set.Subset.antisymm hstrict.le hle)

theorem IsCritical.exists_binary_endpoints_of_projectedFork_le [Finite (∀ i, A i)]
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R) (i : I)
    (hrect : RectangularAt R i)
    (hle : ∀ j : I, i ≠ j → binaryLeftFork (binaryProjection R i j) ⊆ coordinateFork R i) :
    ∃ j : I, i ≠ j ∧ ∀ q : I, q = i ∨ q = j := by
  obtain ⟨j, hji⟩ := exists_ne_coordinate_of_proper_subdirect hsub hR.meet_irreducible.proper i
  exact ⟨j, hji.symm, hR.two_coordinates_of_projectedFork_le hji.symm hrect (hle j hji.symm)⟩

end ImpDichotomy.CSP.Relations
