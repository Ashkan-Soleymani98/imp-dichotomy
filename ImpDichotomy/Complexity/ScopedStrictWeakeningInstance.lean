import ImpDichotomy.Complexity.ScopedLocalWeakeningSemantics
import ImpDichotomy.Complexity.EmbeddedScopedRelationRanks
import ImpDichotomy.CSP.AllWeakerSubdirectOccurrence

/-! # Literal scoped simultaneous weakening and its native solutions -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n k R r : ℕ} {w : (Fin r→D)→D}

theorem embed_table_iff (e : Fin k↪oFin n) (c : CSP.ScopedConstraint (Fin k) D)
    (row : (embedConstraint e c).scope→D) :
    row∈(embedConstraint e c).table ↔
      (fun i => row (mapScopeEquiv e c.scope i))∈c.table := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    simpa only [embedRow_apply] using hb
  · intro h
    refine Finset.mem_image.mpr ⟨_,h,?_⟩
    funext j
    exact congrArg row ((mapScopeEquiv e c.scope).apply_symm_apply j)

theorem scopedRecipe_scope_subset (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c.scope.card≤R) (domains : CSP.Domains (Fin n) D)
    (recipe : Recipe D c.scope.card) : (scopedRecipe c hc domains recipe).scope⊆c.scope := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  change scopeOrderEmbedding c.scope i∈c.scope
  rw [scopeOrderEmbedding_eq]
  exact ((finiteScopeIndex c.scope).symm i).property

theorem scopedRecipe_satisfies_iff (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card)
    (a : ∀x : P.vars,(A.domains x.val : Set D)) :
    (fun x : (scopedRecipe (P.constraints.get j) hc A.domains recipe).scope =>
      (a ⟨x.val,P.scopes_subset _ (List.get_mem _ _)
        (scopedRecipe_scope_subset _ hc _ recipe x.property)⟩).val)∈
      (scopedRecipe (P.constraints.get j) hc A.domains recipe).table ↔
    (constraint (template (P.constraints.get j) hc A.domains) recipe).Satisfies
      (fun i => a (nativeScopeParent P j i)) := by
  have hscope (i : Fin (P.constraints.get j).scope.card) :
      scopeOrderEmbedding (P.constraints.get j).scope i∈P.vars := by
    rw [scopeOrderEmbedding_eq]
    exact P.scopes_subset _ (List.get_mem _ _) ((finiteScopeIndex _).symm i).property
  dsimp only [scopedRecipe]
  rw [embed_table_iff]
  change (fun i : recipe.1 => (a ⟨scopeOrderEmbedding _ i.val,hscope i.val⟩).val)∈recipe.2 ↔ _
  have heq : (fun i : recipe.1 => (a ⟨scopeOrderEmbedding _ i.val,hscope i.val⟩).val)=
      (fun i : recipe.1 => (a (nativeScopeParent P j i.val)).val) := by
    funext i
    apply congrArg (fun x : P.vars => (a x).val)
    apply Subtype.ext
    exact scopeOrderEmbedding_eq _ i.val
  rw [heq]
  rfl

theorem recipe_table_closed (data : Data D R) (recipe : Recipe D data.1.val)
    (hcan : Canonical data recipe)
    (hclosed : ∀i,IsSubuniverse w (data.2.1 i : Set D))
    (hrecipe : (constraint data recipe).Compatible (fun i => restrictedOperation (hclosed i))) :
    IsSubuniverse (powerOperation w) (recipe.2 : Set (recipe.1→D)) := by
  intro rows hrows
  exact hrecipe (fun j i => ⟨rows j i,hcan (rows j) (hrows j) i⟩) hrows

noncomputable def strictConstraints (w : (Fin r→D)→D)
    (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R) (domains : CSP.Domains (Fin n) D) :
    List (CSP.ScopedConstraint (Fin n) D) :=
  (List.ofFn (fun j : Fin P.constraints.length =>
    (strict w (template (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains)).map
      (scopedRecipe (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains))).flatten

theorem mem_strictConstraints (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R) (domains : CSP.Domains (Fin n) D)
    (d : CSP.ScopedConstraint (Fin n) D) :
    d∈strictConstraints w P hcard domains ↔
      ∃(j : Fin P.constraints.length) (recipe : Recipe D (P.constraints.get j).scope.card),
        recipe∈strict w (template (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains) ∧
        d=scopedRecipe (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains recipe := by
  constructor
  · intro hd
    obtain ⟨xs,hxs,hd⟩ := List.mem_flatten.mp hd
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hxs
    subst xs
    obtain ⟨recipe,hrecipe,heq⟩ := List.mem_map.mp hd
    exact ⟨j,recipe,hrecipe,heq.symm⟩
  · rintro ⟨j,recipe,hrecipe,rfl⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,
      List.mem_map.mpr ⟨recipe,hrecipe,rfl⟩⟩

noncomputable def strictInstance (w : (Fin r→D)→D)
    (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R) (domains : CSP.Domains (Fin n) D) :
    CSP.ScopedInstance (Fin n) D where
  vars := P.vars
  domains := domains
  constraints := strictConstraints w P hcard domains
  scopes_subset := by
    intro d hd
    obtain ⟨j,recipe,_,rfl⟩ := (mem_strictConstraints P hcard domains d).mp hd
    exact (scopedRecipe_scope_subset _ _ _ recipe).trans
      (P.scopes_subset _ (List.get_mem _ _))

theorem strictInstance_solutions_iff (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (a : ∀x : P.vars,(A.domains x.val : Set D)) :
    (fun x => (a x).val)∈(strictInstance w P hcard A.domains).Solutions ↔
      a∈(P.domainSystem A).solutionsAfterAllWeakenings (P.domainOperations A) := by
  constructor
  · intro ha j
    apply (domainConstraint_allWeaker_iff P A hne j _ a).mpr
    intro recipe hrecipe
    apply (scopedRecipe_satisfies_iff P A j _ recipe a).mp
    exact ha.2 _ ((mem_strictConstraints P hcard A.domains _).mpr ⟨j,recipe,hrecipe,rfl⟩)
  · intro ha
    refine ⟨fun x => (a x).property,?_⟩
    intro d hd
    obtain ⟨j,recipe,hrecipe,rfl⟩ := (mem_strictConstraints P hcard A.domains d).mp hd
    exact (scopedRecipe_satisfies_iff P A j _ recipe a).mpr
      ((domainConstraint_allWeaker_iff P A hne j _ a).mp (ha j) recipe hrecipe)

end ImpDichotomy.Complexity.LocalWeakeningMachine
