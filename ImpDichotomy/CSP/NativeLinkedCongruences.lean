import ImpDichotomy.CSP.LinkedComponentDomains
import ImpDichotomy.Algebra.MaximalCongruences

/-! # The actual linked congruence of a finite native heterogeneous system -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x}

def System.linkedCongruence (hP : P.PreservedBy w) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (x : X) [Finite (A x)] : OperationCongruence (w x) where
  setoid := {
    r := fun a b => (a, b) ∈ P.LinkedPairs x x
    iseqv := ⟨P.linkedPairs_refl x, fun h => P.linkedPairs_symm h,
      fun h h' => P.linkedPairs_trans h h'⟩
  }
  compatible := P.linkedPairs_compatible hP hr hcycle

theorem System.linkedCongruence_rel (hP : P.PreservedBy w) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (x : X) [Finite (A x)] (a b : A x) :
    (P.linkedCongruence hP hr hcycle x).setoid.r a b ↔ (a, b) ∈ P.LinkedPairs x x := Iff.rfl

theorem System.linkedCongruence_ne_top_of_unlinked (hP : P.PreservedBy w) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (x : X) [Finite (A x)] {a b : A x}
    (hab : (a, b) ∉ P.LinkedPairs x x) : P.linkedCongruence hP hr hcycle x ≠ ⊤ := by
  intro htop
  exact hab ((OperationCongruence.eq_top_iff _).mp htop a b)

end ImpDichotomy.CSP.Heterogeneous
