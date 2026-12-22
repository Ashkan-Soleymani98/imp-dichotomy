import ImpDichotomy.Complexity.FiniteLanguageRanks
import ImpDichotomy.Complexity.NestedRestrictionRanks

/-! # The finite language rank does not rise under actual domain restriction -/

namespace ImpDichotomy.Complexity.FiniteLanguageRanks

open FiniteRelationRanks

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]

theorem clauseRank_mono (R : ℕ) (old new : CSP.Domains X D)
    (hsub : ∀ x,new x⊆old x) (c : CSP.ScopedConstraint X D) :
    clauseRank R new c≤clauseRank R old c :=
  Nat.add_le_add_right (rank_restrict_mono R c.table _ _ (fun i => hsub i.val)) 1

theorem languageRank_mono (R : ℕ) (old new : CSP.Domains X D)
    (hsub : ∀ x,new x⊆old x) (clauses : List (CSP.ScopedConstraint X D)) :
    languageRank R new clauses≤languageRank R old clauses := by
  apply maximum_le
  intro c hc
  exact (clauseRank_mono R old new hsub c).trans (le_maximum_of_mem _ hc)

end ImpDichotomy.Complexity.FiniteLanguageRanks
