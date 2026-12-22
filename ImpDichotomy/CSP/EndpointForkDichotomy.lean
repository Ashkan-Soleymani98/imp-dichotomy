import ImpDichotomy.CSP.ForkComposition

/-!
# The actual within-constraint bridge has exact or expanded forks

For a critical subdirect rectangular relation, two coordinates exhaust the
argument set or an actual third coordinate exists.  The proved projection
fork theorems give exact forks in the first case and strict growth at both
ends in the second.  No arity classification or fork alternative is an
input premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]

theorem IsCritical.endpointBridge_fork_dichotomy [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hrecti : RectangularAt R i) (hrectj : RectangularAt R j) :
    BridgeForkExact (coordinateCongruence w hR.meet_irreducible.closed hsub i hrecti)
      (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj) (endpointBridge R i j) ∨
    BridgeForkExpanded (coordinateCongruence w hR.meet_irreducible.closed hsub i hrecti)
      (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj) (endpointBridge R i j) := by
  classical
  by_cases hcover : ∀ q : I, q = i ∨ q = j
  · left
    constructor
    · rw [endpointBridge_diagonal]
      exact (coordinateFork_eq_binaryLeftFork hij hcover).symm
    · rw [endpointBridge_diagonal]
      exact (coordinateFork_eq_binaryRightFork hij hcover).symm
  · push_neg at hcover
    obtain ⟨l, hli, hlj⟩ := hcover
    right
    constructor
    · rw [endpointBridge_diagonal]
      exact hR.coordinateFork_ssubset_binaryLeftFork hij hli.symm hlj.symm hrecti
    · rw [endpointBridge_diagonal]
      exact hR.coordinateFork_ssubset_binaryRightFork hij hli.symm hlj.symm hrectj

end ImpDichotomy.CSP.Relations
