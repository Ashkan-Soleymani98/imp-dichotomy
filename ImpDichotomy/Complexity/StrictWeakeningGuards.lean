import ImpDichotomy.Complexity.AllStrictWeakeningCorrectness
import ImpDichotomy.Complexity.ScopedDomainUpdateCorrectness

/-! # Preserved guards and strict recursion rank of actual weaker instances -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem strictInstance_boundedArity (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R) (domains : CSP.Domains (Fin n) D) :
    ∀d∈(strictInstance w P hcard domains).constraints,d.scope.card≤R := by
  intro d hd
  obtain ⟨j,recipe,_,rfl⟩ := (mem_strictConstraints P hcard domains d).mp hd
  apply (Finset.card_le_card (scopedRecipe_scope_subset _ _ _ recipe)).trans
  exact hcard _ (List.get_mem _ _)

theorem strictInstance_tables_closed (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R) (domains : CSP.Domains (Fin n) D) :
    ∀d∈(strictInstance w P hcard domains).constraints,
      IsSubuniverse (powerOperation w) (d.table : Set (d.scope→D)) := by
  intro d hd
  obtain ⟨j,recipe,hrecipe,rfl⟩ := (mem_strictConstraints P hcard domains d).mp hd
  obtain ⟨⟨hcan,hclosed,hcompatible,_,_⟩,_⟩ := (mem_strict_iff _ _ _).mp hrecipe
  exact embedded_table_closed w _ _ (recipe_table_closed _ recipe hcan hclosed hcompatible)

theorem strictInstance_languageRank_lt (P : CSP.ScopedInstance (Fin n) D)
    (hP : P.IsOneConsistent) (hne : P.constraints≠[])
    (hcard : ∀c∈P.constraints,c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (hdomains : ∀x,domains x⊆P.domains x) :
    FiniteLanguageRanks.languageRank R domains
      (strictInstance w P hcard P.domains).constraints <
    FiniteLanguageRanks.languageRank R P.domains P.constraints := by
  apply strict_recipe_list_restricted_languageRank_lt w P hP hne hcard _ domains hdomains
  intro d hd
  obtain ⟨j,recipe,hrecipe,rfl⟩ := (mem_strictConstraints P hcard P.domains d).mp hd
  exact ⟨P.constraints.get j,List.get_mem _ _,recipe,(mem_strict_iff _ _ _).mp hrecipe,rfl⟩

theorem solutions_subset_strictInstance (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty) :
    (P.withDomains A.domains).Solutions⊆(strictInstance w P hcard A.domains).Solutions := by
  intro φ hφ
  let a : ∀x : P.vars,(A.domains x.val : Set D) := fun x => ⟨φ x,hφ.1 x⟩
  apply (strictInstance_solutions_iff P hcard A hne a).mpr
  have ha : a∈(P.domainSystem A).Solutions := (P.domainSystem_solutions_iff A a).mpr hφ
  intro j d _ hweak
  exact hweak.1.2 (ha j)

end ImpDichotomy.Complexity.LocalWeakeningMachine
