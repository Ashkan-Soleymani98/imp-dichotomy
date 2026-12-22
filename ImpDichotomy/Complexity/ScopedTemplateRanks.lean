import ImpDichotomy.Complexity.ReindexedRestrictionRanks
import ImpDichotomy.Complexity.CanonicalWeakeningRanks
import ImpDichotomy.Complexity.LocalWeakeningClassification
import ImpDichotomy.Complexity.FiniteLanguageRanks

/-! # Exact current-clause rank of the actual finite weakening classifier template -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm FiniteRelationRanks FiniteLanguageRanks LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {R n m : ℕ}

theorem template_filtered_rank (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) :
    rank R (restrictTable (template c hc domains).2.2 (template c hc domains).2.1)+1=
      clauseRank R domains c := by
  change rank R (restrictTable (reindexTable (finiteScopeIndex c.scope) c.table)
    (fun i => domains ((finiteScopeIndex c.scope).symm i).val))+1=_
  rw [rank_restrict_reindexTable (finiteScopeIndex c.scope) R c.table (fun i : c.scope => domains i.val)]
  rfl

theorem strict_recipe_lt_clauseRank (w : (Fin m→D)→D)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (recipe : Recipe D c.scope.card)
    (hrecipe : IsStrictWeakening w (template c hc domains) recipe)
    (hsub : CSP.Relations.IsSubdirectRelation (source (template c hc domains)).relation) :
    rank R recipe.2+1<clauseRank R domains c := by
  have h := strict_recipe_filtered_rank_lt w (template c hc domains) recipe hrecipe hsub
  rw [←template_filtered_rank c hc domains]
  omega

end ImpDichotomy.Complexity.LocalWeakeningMachine
