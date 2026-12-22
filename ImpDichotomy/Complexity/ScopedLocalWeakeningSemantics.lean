import ImpDichotomy.Complexity.ScopeLocalWeakeningInstances
import ImpDichotomy.Complexity.LocalWeakeningCompleteness
import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.AllWeakerEmbeddings
import ImpDichotomy.CSP.AllWeakerCongruence

/-! # The actual local dictionary and native all-weaker predicates

Only the declared variable carriers need be nonempty. The increasing local
scope enumeration embeds into those literal variables, and the dictionary's
source predicate is exactly the native domain constraint, including nullaries.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

def nativeScopeParent (P : CSP.ScopedInstance (Fin n) D)
    (j : Fin P.constraints.length) : Fin (P.constraints.get j).scope.card→P.vars :=
  fun i => ⟨((finiteScopeIndex (P.constraints.get j).scope).symm i).val,
    P.scopes_subset _ (List.get_mem _ _) ((finiteScopeIndex _).symm i).property⟩

theorem nativeScopeParent_injective (P : CSP.ScopedInstance (Fin n) D)
    (j : Fin P.constraints.length) : Function.Injective (nativeScopeParent P j) := by
  intro i k h
  apply (finiteScopeIndex (P.constraints.get j).scope).symm.injective
  apply Subtype.ext
  exact congrArg (fun x : P.vars => x.val) h

theorem source_template_satisfies (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (a : ∀x : P.vars,(A.domains x.val : Set D)) :
    (source (template (P.constraints.get j) hc A.domains)).Satisfies
      (fun i => a (nativeScopeParent P j i)) ↔ (P.domainConstraint A j).Satisfies a := by
  change (fun i => (a (nativeScopeParent P j i)).val)∈
    (P.constraints.get j).table.image (fun row i => row ((finiteScopeIndex _).symm i)) ↔ _
  constructor
  · rintro h
    obtain ⟨row,hrow,heq⟩ := Finset.mem_image.mp h
    have heq' : row=(fun x : (P.constraints.get j).scope =>
        (a ⟨x.val,P.scopes_subset _ (List.get_mem _ _) x.property⟩).val) := by
      funext x
      have h : row x=(a (nativeScopeParent P j (finiteScopeIndex _ x))).val := by
        simpa only [Equiv.symm_apply_apply] using congrFun heq (finiteScopeIndex _ x)
      exact h.trans (congrArg (fun y : (P.constraints.get j).scope =>
        (a ⟨y.val,P.scopes_subset _ (List.get_mem _ _) y.property⟩).val)
          ((finiteScopeIndex _).symm_apply_apply x))
    change (fun x : (P.constraints.get j).scope =>
      (a ⟨x.val,P.scopes_subset _ (List.get_mem _ _) x.property⟩).val)∈(P.constraints.get j).table
    exact heq' ▸ hrow
  · intro h
    refine Finset.mem_image.mpr ⟨_,h,?_⟩
    rfl

theorem source_template_scopeVariables (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R) :
    ((source (template (P.constraints.get j) hc A.domains)).pushForward
      (A := fun x : P.vars => (A.domains x.val : Set D))
      (nativeScopeParent P j)).scopeVariables=(P.domainConstraint A j).scopeVariables := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(finiteScopeIndex _).symm i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨finiteScopeIndex _ i,?_⟩
    apply Subtype.ext
    change ((finiteScopeIndex (P.constraints.get j).scope).symm
      (finiteScopeIndex (P.constraints.get j).scope i)).val=i.val
    rw [Equiv.symm_apply_apply]

theorem source_template_predicate (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R) :
    ((source (template (P.constraints.get j) hc A.domains)).pushForward
      (A := fun x : P.vars => (A.domains x.val : Set D))
      (nativeScopeParent P j)).predicate=(P.domainConstraint A j).predicate := by
  ext a
  exact source_template_satisfies P A j hc a

theorem domainConstraint_allWeaker_iff (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars, (A.domains x.val).Nonempty)
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R)
    (a : ∀x : P.vars,(A.domains x.val : Set D)) :
    a∈(P.domainConstraint A j).allWeaker (P.domainOperations A) ↔
      ∀recipe∈strict w (template (P.constraints.get j) hc A.domains),
        (constraint (template (P.constraints.get j) hc A.domains) recipe).Satisfies
          (fun i => a (nativeScopeParent P j i)) := by
  letI : ∀x : P.vars, Nonempty (A.domains x.val : Set D) := fun x =>
    (Set.nonempty_coe_sort).mpr (hne x)
  rw [←Constraint.allWeaker_congr (source_template_scopeVariables P A j hc)
    (source_template_predicate P A j hc) (P.domainOperations A)]
  rw [Constraint.allWeaker_pushForward_iff _ (nativeScopeParent_injective P j) _
    Function.surjective_id]
  exact LocalWeakeningCatalogue.allWeaker_iff w _
    (fun i => A.closed (nativeScopeParent P j i).val) _

end ImpDichotomy.Complexity.LocalWeakeningMachine
