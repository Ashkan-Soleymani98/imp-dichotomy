import ImpDichotomy.Complexity.MaintainedPrimeParameterCoordinates
import ImpDichotomy.CSP.FullPrimeProjectionLearning

/-! # The actual maintained-chart learner on a full prime projection -/

namespace ImpDichotomy.Complexity.MaintainedPrimeLearningMachine

open Algebra CSP

variable {D : Type} [Fintype D] [DecidableEq D] {m n h : ℕ}
variable (p : ℕ) [Fact p.Prime]

/-- The equation is derived from full prime projection and actual sum
closure; no coefficients or affine-relation oracle are supplied. The query
interpretation is the explicit semantic guard for this actual program. -/
theorem learned_full_prime_projection_correct (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (alphabet : List (ZMod p)) (complete : ∀a,a∈alphabet)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin (h+1)→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis)
    (R : Set ((Fin h→ZMod p)×ZMod p))
    (hR : IsSubuniverse (sumOperation (G := (Fin h→ZMod p)×ZMod p) (k := m)) R)
    (hproj : PrimeAffine.FullFirstProjection R)
    (horacle : ∀t : Fin (h+1)→ZMod p,
      MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn t,context)=true ↔ (Fin.tail t,t 0)∈R)
    (u : Fin h→ZMod p) (z : ZMod p) :
    (AnchoredAffineLearningMachine.decodeEquation (h+1) (learned p w hm alphabet solve context)).Holds (Fin.cons z u) ↔
      (u,z)∈R := by
  rw [learned,declarations_canonical p context point basis hchart,
    AffineLearningMachine.decode_fullEquation_replicate alphabet (MaintainedPrimeParameterMachine.test p w hm solve) context
      (fun t : Fin (h+1)→ZMod p=>MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn t,context)) (fun _=>rfl)]
  exact PrimeAffine.learn_full_prime_projection_correct hm hR hproj alphabet complete _ horacle u z

end ImpDichotomy.Complexity.MaintainedPrimeLearningMachine
