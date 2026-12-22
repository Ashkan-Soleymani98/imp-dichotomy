import ImpDichotomy.CSP.CenterFreeRelations
import ImpDichotomy.Algebra.RichBranchLinearity

/-!
# Rich relations in the actual center-free simple branch

The full-reflexivity premise of the rich group construction is now derived
from the proved center classification. Hence any compatible strongly rich
relation of arity at least three produces a concrete abelian-group sum
operation in this branch. This statement retains its exact simplicity,
binary-absorber and center hypotheses.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k n : ℕ}

theorem exists_abelian_sum_of_rich_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    (hn : 3 ≤ n) {R : Set (Fin n → D)}
    (hR : IsSubuniverse (powerOperation w) R) (hrich : StronglyRich R) :
    ∃ group : AddCommGroup D, letI := group; w = sumOperation := by
  have hfull : ∀ m : ℕ, ∀ S : Set (Fin m → D), 3 ≤ m → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ := by
    intro m S hm hrefl hclosed
    exact reflexive_full_of_no_center hw hk hsimple hno hnocenter hm hclosed hrefl
  obtain ⟨T, hT, hclosed⟩ := exists_stronglyRich_ternary_slice hn hrich hR hw.1.1
  let zero : D := Classical.arbitrary D
  refine ⟨richAddCommGroup hT hclosed hw.1.1 hfull zero zero, ?_⟩
  exact rich_special_wnu_eq_sum hT hclosed hw hfull zero zero

end ImpDichotomy.CSP.AlgebraicReductions
