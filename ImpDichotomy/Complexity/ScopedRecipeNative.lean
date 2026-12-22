import ImpDichotomy.Complexity.ScopedStrictWeakeningInstance
import ImpDichotomy.Complexity.ScopedNativeWeakening
import ImpDichotomy.CSP.ArgumentEquivalenceNoDummy

/-! # Actual instantiated recipe clauses retain compatibility and genuine arguments -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

def nativeRecipeScope (P : CSP.ScopedInstance (Fin n) D)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (recipe : Recipe D (P.constraints.get j).scope.card) :
    (scopedRecipe (P.constraints.get j) hc domains recipe).scope⊆P.vars :=
  (scopedRecipe_scope_subset _ hc domains recipe).trans (P.scopes_subset _ (List.get_mem _ _))

noncomputable def nativeRecipe (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card) :
    CSP.Heterogeneous.Constraint P.vars (fun x => (A.domains x.val : Set D)) :=
  (scopedRecipe (P.constraints.get j) hc A.domains recipe).onCarriers P.vars
    (nativeRecipeScope P j hc A.domains recipe) A.domains

instance nativeRecipe_indexDecidableEq (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card) :
    DecidableEq (nativeRecipe P A j hc recipe).Index :=
  inferInstanceAs (DecidableEq (scopedRecipe (P.constraints.get j) hc A.domains recipe).scope)

theorem nativeRecipe_satisfies_iff (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card)
    (a : ∀x : P.vars,(A.domains x.val : Set D)) :
    (nativeRecipe P A j hc recipe).Satisfies a ↔
      (constraint (template (P.constraints.get j) hc A.domains) recipe).Satisfies
        (fun i => a (nativeScopeParent P j i)) :=
  scopedRecipe_satisfies_iff P A j hc recipe a

theorem nativeRecipe_scopeVariables (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card) :
    ((constraint (template (P.constraints.get j) hc A.domains) recipe).pushForward
      (A := fun x : P.vars => (A.domains x.val : Set D)) (nativeScopeParent P j)).scopeVariables=
      (nativeRecipe P A j hc recipe).scopeVariables := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    apply CSP.ScopedConstraint.onCarriers_scopeVariables _ P.vars _ A.domains _ |>.mpr
    exact Finset.mem_map.mpr ⟨i.val,i.property,scopeOrderEmbedding_eq _ i.val⟩
  · intro hx
    have hm := (CSP.ScopedConstraint.onCarriers_scopeVariables _ P.vars _ A.domains x).mp hx
    obtain ⟨i,hi,heq⟩ := Finset.mem_map.mp hm
    refine ⟨⟨i,hi⟩,Subtype.ext ?_⟩
    exact (scopeOrderEmbedding_eq _ i).symm.trans heq

theorem nativeRecipe_weaker_source (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card)
    (hrecipe : IsWeakening w (template (P.constraints.get j) hc A.domains) recipe) :
    (nativeRecipe P A j hc recipe).WeakerOrEquivalent (P.domainConstraint A j) := by
  refine ⟨?_,?_⟩
  · intro x hx
    have hm := (CSP.ScopedConstraint.onCarriers_scopeVariables _ P.vars _ A.domains x).mp hx
    exact ⟨⟨x.val,scopedRecipe_scope_subset _ hc _ recipe hm⟩,Subtype.ext rfl⟩
  · intro a ha
    apply (nativeRecipe_satisfies_iff P A j hc recipe a).mpr
    exact hrecipe.2.choose_spec.2.2.2 ((source_template_satisfies P A j hc a).mpr ha)

theorem nativeRecipe_compatible (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card)
    (hrecipe : IsWeakening w (template (P.constraints.get j) hc A.domains) recipe) :
    (nativeRecipe P A j hc recipe).Compatible (P.domainOperations A) := by
  obtain ⟨hcan,hclosed,hcompat,_,_⟩ := hrecipe
  exact CSP.ScopedConstraint.onCarriers_compatible w _ P.vars _ A
    (embedded_table_closed w _ _ (recipe_table_closed _ recipe hcan hclosed hcompat))

theorem nativeRecipe_noDummy (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (recipe : Recipe D (P.constraints.get j).scope.card)
    (hrecipe : IsWeakening w (template (P.constraints.get j) hc A.domains) recipe) :
    CSP.Relations.NoDummy (nativeRecipe P A j hc recipe).relation := by
  letI : ∀x : P.vars,Nonempty (A.domains x.val : Set D) :=
    fun x => Set.nonempty_coe_sort.mpr (hne x)
  let old := (constraint (template (P.constraints.get j) hc A.domains) recipe).pushForward
    (A := fun x : P.vars => (A.domains x.val : Set D)) (nativeScopeParent P j)
  let target := nativeRecipe P A j hc recipe
  letI : DecidableEq old.Index := inferInstanceAs (DecidableEq recipe.1)
  letI : DecidableEq target.Index := nativeRecipe_indexDecidableEq P A j hc recipe
  have hscope : old.scopeVariables=target.scopeVariables := nativeRecipe_scopeVariables P A j hc recipe
  have hpred : old.predicate=target.predicate := by
    ext a
    exact (nativeRecipe_satisfies_iff P A j hc recipe a).symm
  have hinj : Function.Injective old.scope := by
    intro i k h
    apply Subtype.ext
    exact nativeScopeParent_injective P j h
  have hno : CSP.Relations.NoDummy old.relation := hrecipe.2.choose_spec.2.1
  obtain ⟨e⟩ := old.exists_equivalentByArguments target hinj
    (CSP.ScopedConstraint.onCarriers_scope_injective _ P.vars _ A.domains) hno
    ⟨hscope.symm.subset,hpred.subset⟩ hpred.symm
  exact CSP.Heterogeneous.Constraint.EquivalentByArguments.noDummy old target e hno

end ImpDichotomy.Complexity.LocalWeakeningMachine
