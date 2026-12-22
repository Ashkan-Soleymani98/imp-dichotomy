import ImpDichotomy.CSP.RelationBridges
import ImpDichotomy.CSP.ReflexiveBridges

/-!
# Actual bridge preservation by a derived term operation

Replacing the basic operation by a syntactic term keeps the original
congruence relations and every bridge field.  The new compatibility is
proved by induction on the term.  This permits the special WNU actually
derived on a polynomial retract to be used with its actual bridge.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k r : ℕ} {w : (Fin k → D) → D}

def termCongruence (c : OperationCongruence w) (term : AlgebraTerm k (Fin r)) :
    OperationCongruence (term.eval w) where
  setoid := c.setoid
  compatible := by
    intro a b hab
    induction term with
    | var i => exact hab i
    | node children ih => exact c.compatible _ _ ih

@[simp]
theorem termCongruence_rel (c : OperationCongruence w) (term : AlgebraTerm k (Fin r)) (a b : D) :
    (termCongruence c term).setoid.r a b ↔ c.setoid.r a b := Iff.rfl

theorem IsBridge.term {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (term : AlgebraTerm k (Fin r)) :
    IsBridge (termCongruence c term) (termCongruence d term) B := by
  refine ⟨?_, hB.left_stable, hB.right_stable, hB.left_projection, hB.right_projection, hB.matching⟩
  intro a b hab
  induction term with
  | var i => exact hab i
  | node children ih =>
    exact hB.compatible
      (fun j => ((children j).eval w (fun q => (a q).1),
        (children j).eval w (fun q => (a q).2)))
      (fun j => ((children j).eval w (fun q => (b q).1),
        (children j).eval w (fun q => (b q).2))) ih

end ImpDichotomy.CSP.Relations
