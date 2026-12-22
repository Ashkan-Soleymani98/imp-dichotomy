import ImpDichotomy.Complexity.ScopedRecipeNative
import ImpDichotomy.CSP.EmbeddedPredicateImages

/-! # Every native compatible weakening has an actual scope-respecting recipe

The initial local assignment image may use all source variables. After the
proved normalization, genuine-argument witnesses force the emitted recipe's
support back inside the actual target scope. Predicate implication alone is
never used to infer that support inclusion.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem exists_native_recipe_below (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (d : CSP.Heterogeneous.Constraint P.vars (fun x => (A.domains x.val : Set D)))
    (hd : d.Compatible (P.domainOperations A))
    (hweak : d.WeakerOrEquivalent (P.domainConstraint A j)) :
    ∃recipe∈all w (template (P.constraints.get j) hc A.domains),
      (nativeRecipe P A j hc recipe).WeakerOrEquivalent d ∧
      (nativeRecipe P A j hc recipe).SemanticallyEquivalent d := by
  letI : ∀x : P.vars,Nonempty (A.domains x.val : Set D) :=
    fun x => Set.nonempty_coe_sort.mpr (hne x)
  let data := template (P.constraints.get j) hc A.domains
  let parent := nativeScopeParent P j
  let pulled := CSP.Heterogeneous.Constraint.localPredicateImage parent d
  have hsource : d.WeakerOrEquivalent ((source data).pushForward
      (A := fun x : P.vars => (A.domains x.val : Set D)) parent) := by
    change d.WeakerOrEquivalent ((source (template (P.constraints.get j) hc A.domains)).pushForward
      (A := fun x : P.vars => (A.domains x.val : Set D)) (nativeScopeParent P j))
    simpa only [CSP.Heterogeneous.Constraint.WeakerOrEquivalent,
      source_template_scopeVariables P A j hc,source_template_predicate P A j hc] using hweak
  have hpulled : pulled.Compatible (fun i => restrictedOperation (A.closed (parent i).val)) :=
    CSP.Heterogeneous.Constraint.localPredicateImage_compatible parent d (P.domainOperations A) hd
  have hpweak := CSP.Heterogeneous.Constraint.localPredicateImage_weaker parent
    (A := fun x : P.vars => (A.domains x.val : Set D))
    (nativeScopeParent_injective P j) (source data) Function.surjective_id d hsource
  obtain ⟨recipe,hrecipe,heq⟩ := exists_recipe_equivalent w data
    (fun i => A.closed (parent i).val) pulled hpulled hpweak
  have hpred : (nativeRecipe P A j hc recipe).predicate=d.predicate := by
    have hembed : (nativeRecipe P A j hc recipe).predicate=
        (CSP.Heterogeneous.Constraint.restrictAssignment parent) ⁻¹' (constraint data recipe).predicate := by
      ext a
      exact nativeRecipe_satisfies_iff P A j hc recipe a
    rw [hembed,heq]
    apply CSP.Heterogeneous.Constraint.localPredicateImage_preimage
    intro k
    obtain ⟨i,hi⟩ := hsource.1 ⟨k,rfl⟩
    exact ⟨i,hi⟩
  have hno := nativeRecipe_noDummy P A hne j hc recipe ((mem_all_iff _ _ _).mp hrecipe)
  have hscope := CSP.Heterogeneous.Constraint.scopeVariables_subset_of_equivalent_noDummy
    (nativeRecipe P A j hc recipe) d
    (CSP.ScopedConstraint.onCarriers_scope_injective _ P.vars _ A.domains) hno hpred
  exact ⟨recipe,hrecipe,⟨hscope,hpred.symm.subset⟩,hpred⟩

end ImpDichotomy.Complexity.LocalWeakeningMachine
