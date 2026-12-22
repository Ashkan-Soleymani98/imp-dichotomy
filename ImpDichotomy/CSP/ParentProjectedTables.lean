import ImpDichotomy.CSP.ProjectedNativeCovers
import ImpDichotomy.CSP.CopiedReductions

/-!
# Literal original projections for copied constraint tables

The parent image of a copied physical scope is an actual finite set. An
actual native weakening proves that this image lies in the selected
original constraint scope. Projecting that original table onto this image
therefore has exactly the required scope, the first construction in the
irreducibility proof of Zhuk 6.1.
-/

namespace ImpDichotomy.CSP

open Algebra AlgebraicReductions

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

def ScopedConstraint.parentScope (c : ScopedConstraint Y D) (parent : Y → X) : Finset X := c.scope.image parent

def ScopedInstance.parentOnVars (U : ScopedInstance Y D) (P : ScopedInstance X D) (parent : Y → X)
    (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars) : U.vars → P.vars :=
  fun y => ⟨parent y.val, hparent y.val y.property⟩

theorem ScopedInstance.parentScope_subset_of_native_weaker
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ScopedInstance.ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (j : Fin U.constraints.length) (source : Fin P.constraints.length)
    (hweak : (((U.domainSystem (A.copy parent)).constraint j).pushForward (U.parentOnVars P parent hparent)).WeakerOrEquivalent
      ((P.domainSystem A).constraint source)) :
    (U.constraints.get j).parentScope parent ⊆ (P.constraints.get source).scope := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  let v : ((U.domainSystem (A.copy parent)).constraint j).Index := ⟨y, hy⟩
  have hscope : U.parentOnVars P parent hparent
      (((U.domainSystem (A.copy parent)).constraint j).scope v) ∈
      ((P.domainSystem A).constraint source).scopeVariables := hweak.1 ⟨v, rfl⟩
  obtain ⟨i, hi⟩ := hscope
  have hval : i.val = parent y := congrArg (fun x : P.vars => x.val) hi
  exact hval ▸ i.property

theorem ScopedInstance.original_parent_projection_scope
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ScopedInstance.ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (j : Fin U.constraints.length) (source : Fin P.constraints.length)
    (hweak : (((U.domainSystem (A.copy parent)).constraint j).pushForward (U.parentOnVars P parent hparent)).WeakerOrEquivalent
      ((P.domainSystem A).constraint source)) :
    ((P.constraints.get source).project P.domains ((U.constraints.get j).parentScope parent)).scope =
      (U.constraints.get j).parentScope parent :=
  Finset.inter_eq_right.mpr (P.parentScope_subset_of_native_weaker U A parent hparent j source hweak)

end ImpDichotomy.CSP
