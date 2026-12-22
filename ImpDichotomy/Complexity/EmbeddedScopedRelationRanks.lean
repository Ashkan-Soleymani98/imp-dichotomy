import ImpDichotomy.Complexity.ScopeLocalWeakeningInstances
import ImpDichotomy.Complexity.ScopedWeakeningRankGuards
import ImpDichotomy.Complexity.LanguageRestrictionRanks

/-! # The actual globally instantiated recipe keeps its intrinsic local table rank -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm FiniteRelationRanks FiniteLanguageRanks LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem restrictTable_eq_of_canonical {I : Type} [Fintype I] [DecidableEq I]
    (T : Finset (I → D)) (domains : I → Finset D) (hcan : TableCanonical domains T) :
    restrictTable T domains=T := by
  ext row
  rw [mem_restrictTable]
  exact and_iff_left_of_imp (hcan row)

theorem embedded_clauseRank (e : Fin k↪oFin n) (c : CSP.ScopedConstraint (Fin k) D)
    (domains : CSP.Domains (Fin n) D) :
    clauseRank R domains (embedConstraint e c)=clauseRank R (fun i => domains (e i)) c := by
  have hprofile : (fun j : c.scope.map e.toEmbedding => domains j.val)=
      fun j => domains (e ((mapScopeEquiv e c.scope).symm j).val) := by
    funext j
    apply congrArg domains
    exact (congrArg Subtype.val ((mapScopeEquiv e c.scope).apply_symm_apply j)).symm
  unfold clauseRank
  change rank R (restrictTable (reindexTable (mapScopeEquiv e c.scope) c.table)
    (fun j => domains j.val))+1=_
  rw [hprofile,rank_restrict_reindexTable (mapScopeEquiv e c.scope) R c.table
    (fun i : c.scope => domains (e i.val))]

theorem embedded_recipe_clauseRank (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (recipe : Recipe D c.scope.card)
    (hcan : Canonical (template c hc domains) recipe) :
    clauseRank R domains (embedConstraint (scopeOrderEmbedding c.scope) ⟨recipe.1,recipe.2⟩)=
      rank R recipe.2+1 := by
  rw [embedded_clauseRank]
  unfold clauseRank
  rw [restrictTable_eq_of_canonical]
  intro row hrow i
  simpa only [scopeOrderEmbedding_eq] using hcan row hrow i

theorem strict_embedded_recipe_lt (w : (Fin m→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c∈P.constraints) (hcard : c.scope.card≤R)
    (recipe : Recipe D c.scope.card)
    (hrecipe : IsStrictWeakening w (template c hcard P.domains) recipe) :
    clauseRank R P.domains (embedConstraint (scopeOrderEmbedding c.scope) ⟨recipe.1,recipe.2⟩)<
      clauseRank R P.domains c := by
  rw [embedded_recipe_clauseRank c hcard P.domains recipe hrecipe.1.1]
  exact strict_recipe_lt_of_oneConsistent w P hP c hc hcard recipe hrecipe

theorem strict_recipe_list_languageRank_lt (w : (Fin m→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (hne : P.constraints≠[])
    (hcard : ∀ c∈P.constraints,c.scope.card≤R)
    (new : List (CSP.ScopedConstraint (Fin n) D))
    (hnew : ∀ d∈new,∃ (c : CSP.ScopedConstraint (Fin n) D) (hc : c∈P.constraints)
      (recipe : Recipe D c.scope.card),
      IsStrictWeakening w (template c (hcard c hc) P.domains) recipe ∧
      d=embedConstraint (scopeOrderEmbedding c.scope) ⟨recipe.1,recipe.2⟩) :
    languageRank R P.domains new<languageRank R P.domains P.constraints := by
  apply all_strict_children_drop _ _ _ _ _ hne
  intro d hd
  obtain ⟨c,hc,recipe,hrecipe,rfl⟩ := hnew d hd
  exact ⟨c,hc,strict_embedded_recipe_lt w P hP c hc (hcard c hc) recipe hrecipe⟩

theorem strict_recipe_list_restricted_languageRank_lt (w : (Fin m→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (hne : P.constraints≠[])
    (hcard : ∀ c∈P.constraints,c.scope.card≤R)
    (new : List (CSP.ScopedConstraint (Fin n) D))
    (domains : CSP.Domains (Fin n) D) (hdomains : ∀ x,domains x⊆P.domains x)
    (hnew : ∀ d∈new,∃ (c : CSP.ScopedConstraint (Fin n) D) (hc : c∈P.constraints)
      (recipe : Recipe D c.scope.card),
      IsStrictWeakening w (template c (hcard c hc) P.domains) recipe ∧
      d=embedConstraint (scopeOrderEmbedding c.scope) ⟨recipe.1,recipe.2⟩) :
    languageRank R domains new<languageRank R P.domains P.constraints :=
  (languageRank_mono R P.domains domains hdomains new).trans_lt
    (strict_recipe_list_languageRank_lt w P hP hne hcard new hnew)

end ImpDichotomy.Complexity.LocalWeakeningMachine
