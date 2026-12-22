import ImpDichotomy.CSP.ParentProjectedTables

/-!
# The actual finite original projected witness in Zhuk 6.1

Include every distinct-parent original-constraint witness for each copied
constraint. All such pairs form a finite set. Their actual original table
projections, with the actual parent-image scopes, define a literal scoped
projected subinstance of the original problem. Including all witnesses
avoids any supplied constraint-selection or projected-instance principle.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

noncomputable def parentProjectionPairs
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars) :
    Finset (Fin U.constraints.length × Fin P.constraints.length) := by
  classical
  exact Finset.univ.filter fun q =>
    Function.Injective (((U.domainSystem (A.copy parent)).constraint q.1).pushForward
      (A := fun x : P.vars => (A.domains x.val : Set D))
      (U.parentOnVars P parent hparent)).scope ∧
    (((U.domainSystem (A.copy parent)).constraint q.1).pushForward (U.parentOnVars P parent hparent)).WeakerOrEquivalent
      ((P.domainSystem A).constraint q.2)

theorem mem_parentProjectionPairs
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (q : Fin U.constraints.length × Fin P.constraints.length) :
    q ∈ P.parentProjectionPairs U A parent hparent ↔
      Function.Injective (((U.domainSystem (A.copy parent)).constraint q.1).pushForward
        (A := fun x : P.vars => (A.domains x.val : Set D))
        (U.parentOnVars P parent hparent)).scope ∧
      (((U.domainSystem (A.copy parent)).constraint q.1).pushForward (U.parentOnVars P parent hparent)).WeakerOrEquivalent
        ((P.domainSystem A).constraint q.2) := by
  classical
  simp only [parentProjectionPairs, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def parentProjectedInstance
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars) : ScopedInstance X D where
  vars := U.vars.image parent
  domains := P.domains
  constraints := (P.parentProjectionPairs U A parent hparent).toList.map fun q =>
    (P.constraints.get q.2).project P.domains ((U.constraints.get q.1).parentScope parent)
  scopes_subset := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hq' := (P.mem_parentProjectionPairs U A parent hparent q).mp (Finset.mem_toList.mp hq)
    rw [P.original_parent_projection_scope U A parent hparent q.1 q.2 hq'.2]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y, U.scopes_subset _ (List.get_mem _ _) hy, rfl⟩

theorem parentProjectedInstance_isProjected
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars) :
    (P.parentProjectedInstance U A parent hparent).IsProjectedSubinstance P := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hparent y hy
  · intro c hc
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, List.get_mem _ q.2, _, rfl⟩

end ImpDichotomy.CSP.ScopedInstance
