import ImpDichotomy.Complexity.ScopedAllWeakeningPool

/-! # Native guards and arbitrary-constraint completeness of the emitted pool -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem poolInstance_boundedArity (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (domains : CSP.Domains (Fin n) D) : (poolInstance w P hcard domains).BoundedArity R := by
  intro d hd
  obtain ⟨j,recipe,_,rfl⟩ := (mem_allConstraints P hcard domains d).mp hd
  exact (Finset.card_le_card (scopedRecipe_scope_subset _ _ _ recipe)).trans
    (hcard _ (List.get_mem _ _))

theorem poolInstance_tables_closed (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (domains : CSP.Domains (Fin n) D) :
    ∀c∈(poolInstance w P hcard domains).constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)) := by
  intro c hc
  obtain ⟨j,recipe,hrecipe,rfl⟩ := (mem_allConstraints P hcard domains c).mp hc
  obtain ⟨hcan,hclosed,hcompat,_,_⟩ := (mem_all_iff _ _ _).mp hrecipe
  exact embedded_table_closed w _ _ (recipe_table_closed _ recipe hcan hclosed hcompat)

theorem poolConstraint_eq_recipe (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (k : Fin (poolInstance w P hcard A.domains).constraints.length) :
    ∃(j : Fin P.constraints.length) (recipe : Recipe D (P.constraints.get j).scope.card),
      recipe∈all w (template (P.constraints.get j) (hcard _ (List.get_mem _ _)) A.domains) ∧
      (poolInstance w P hcard A.domains).domainConstraint A k=
        nativeRecipe P A j (hcard _ (List.get_mem _ _)) recipe := by
  obtain ⟨j,recipe,hrecipe,heq⟩ :=
    (mem_allConstraints P hcard A.domains _).mp (List.get_mem _ k)
  refine ⟨j,recipe,hrecipe,?_⟩
  exact CSP.ScopedConstraint.onCarriers_congr P.vars A.domains _ _ heq
    ((poolInstance w P hcard A.domains).scopes_subset _ (List.get_mem _ k))
    (nativeRecipeScope P j _ A.domains recipe)

theorem poolConstraint_compatible (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (k : Fin (poolInstance w P hcard A.domains).constraints.length) :
    ((poolInstance w P hcard A.domains).domainConstraint A k).Compatible (P.domainOperations A) := by
  obtain ⟨j,recipe,hrecipe,heq⟩ := poolConstraint_eq_recipe P hcard A k
  rw [heq]
  exact nativeRecipe_compatible P A j _ recipe ((mem_all_iff _ _ _).mp hrecipe)

theorem poolConstraint_weaker_original (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (k : Fin (poolInstance w P hcard A.domains).constraints.length) :
    ∃j,((poolInstance w P hcard A.domains).domainConstraint A k).WeakerOrEquivalent
      (P.domainConstraint A j) := by
  obtain ⟨j,recipe,hrecipe,heq⟩ := poolConstraint_eq_recipe P hcard A k
  refine ⟨j,?_⟩
  rw [heq]
  exact nativeRecipe_weaker_source P A j _ recipe ((mem_all_iff _ _ _).mp hrecipe)

theorem onCarriers_recipe_noDummy (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card)
    (hrecipe : IsWeakening w (template (P.constraints.get j) hc A.domains) recipe)
    (c : CSP.ScopedConstraint (Fin n) D) (hscope : c.scope⊆P.vars)
    (heq : c=scopedRecipe (P.constraints.get j) hc A.domains recipe) :
    CSP.Relations.NoDummy (c.onCarriers P.vars hscope A.domains).relation := by
  subst c
  exact nativeRecipe_noDummy P A hne j hc recipe hrecipe

theorem poolConstraint_noDummy (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (k : Fin (poolInstance w P hcard A.domains).constraints.length) :
    CSP.Relations.NoDummy (((poolInstance w P hcard A.domains).domainSystem A).constraint k).relation := by
  obtain ⟨j,recipe,hrecipe,heq⟩ :=
    (mem_allConstraints P hcard A.domains _).mp (List.get_mem _ k)
  exact onCarriers_recipe_noDummy P A hne j _ recipe ((mem_all_iff _ _ _).mp hrecipe)
    _ ((poolInstance w P hcard A.domains).scopes_subset _ (List.get_mem _ k)) heq

theorem poolInstance_native_complete (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (j : Fin P.constraints.length)
    (d : CSP.Heterogeneous.Constraint P.vars (fun x => (A.domains x.val : Set D)))
    (hd : d.Compatible (P.domainOperations A)) (hweak : d.WeakerOrEquivalent (P.domainConstraint A j)) :
    ∃k,((poolInstance w P hcard A.domains).domainConstraint A k).WeakerOrEquivalent d ∧
      ((poolInstance w P hcard A.domains).domainConstraint A k).SemanticallyEquivalent d := by
  obtain ⟨recipe,hrecipe,hw,hp⟩ := exists_native_recipe_below P A hne j
    (hcard _ (List.get_mem _ _)) d hd hweak
  have hm := (mem_allConstraints (w := w) P hcard A.domains _).mpr ⟨j,recipe,hrecipe,rfl⟩
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hm
  have heq : (poolInstance w P hcard A.domains).domainConstraint A k=
      nativeRecipe P A j (hcard _ (List.get_mem _ _)) recipe :=
    CSP.ScopedConstraint.onCarriers_congr P.vars A.domains _ _ hk
      ((poolInstance w P hcard A.domains).scopes_subset _ (List.get_mem _ k))
      (nativeRecipeScope P j _ A.domains recipe)
  exact ⟨k,heq.symm ▸ hw,heq.symm ▸ hp⟩

end ImpDichotomy.Complexity.LocalWeakeningMachine
