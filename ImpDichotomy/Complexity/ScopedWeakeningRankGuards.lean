import ImpDichotomy.Complexity.ScopedTemplateRanks
import ImpDichotomy.CSP.Irreducibility

/-! # The actual one-consistency guard supplies the local rank theorem's subdirectness -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm FiniteRelationRanks FiniteLanguageRanks LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {R n m : ℕ}

theorem template_subdirect (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (hsub : c.IsSubdirect domains) :
    CSP.Relations.IsSubdirectRelation (source (template c hc domains)).relation := by
  intro i a
  obtain ⟨u,hu,hadm,hui⟩ := hsub ((finiteScopeIndex c.scope).symm i) a.val a.property
  let row : ∀ j,(domains ((finiteScopeIndex c.scope).symm j).val : Set D) :=
    fun j => ⟨u ((finiteScopeIndex c.scope).symm j),hadm _⟩
  refine ⟨row,?_,Subtype.ext hui⟩
  exact Finset.mem_image.mpr ⟨u,hu,rfl⟩

theorem strict_recipe_lt_of_oneConsistent (w : (Fin m→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c∈P.constraints) (hcard : c.scope.card≤R)
    (recipe : Recipe D c.scope.card)
    (hrecipe : IsStrictWeakening w (template c hcard P.domains) recipe) :
    rank R recipe.2+1<clauseRank R P.domains c :=
  strict_recipe_lt_clauseRank w c hcard P.domains recipe hrecipe
    (template_subdirect c hcard P.domains (hP c hc))

end ImpDichotomy.Complexity.LocalWeakeningMachine
