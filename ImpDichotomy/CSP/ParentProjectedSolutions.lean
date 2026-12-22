import ImpDichotomy.CSP.ParentProjectedInstance
import ImpDichotomy.CSP.ParentProjectionSupports

/-!
# Original projected assignments give actual copied solutions

For a genuine distinct-parent weakening the corresponding original
projection is a literal listed constraint of the constructed witness.
Reflexive copied constraints are satisfied directly by the actual parent
assignment. Thus no original-projection solution-pullback principle is
supplied as an input.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

noncomputable def parentProjectedAssignment
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (a : ∀ x : P.vars, (A.domains x.val : Set D)) :
    (P.parentProjectedInstance U A parent hparent).vars → D :=
  fun x => (a ⟨x.val, (P.parentProjectedInstance_isProjected U A parent hparent).1 x.property⟩).val

theorem parentProjectedAssignment_gives_native_solution
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (hcover : ExpandedCovering (P.domainSystem A) (U.parentOnVars P parent hparent)
      (U.domainSystem (A.copy parent)))
    (a : ∀ x : P.vars, (A.domains x.val : Set D))
    (ha : P.parentProjectedAssignment U A parent hparent a ∈
      (P.parentProjectedInstance U A parent hparent).Solutions) :
    (fun y : U.vars => a (U.parentOnVars P parent hparent y)) ∈
      (U.domainSystem (A.copy parent)).Solutions := by
  classical
  intro j
  rcases hcover.constraint j with ⟨hinj, source, hweak⟩ | ⟨_, href⟩
  · have hpair := (P.mem_parentProjectionPairs U A parent hparent (j, source)).mpr ⟨hinj, hweak⟩
    have hmem : (P.constraints.get source).project P.domains ((U.constraints.get j).parentScope parent) ∈
        (P.parentProjectedInstance U A parent hparent).constraints :=
      List.mem_map.mpr ⟨(j, source), Finset.mem_toList.mpr hpair, rfl⟩
    apply P.parent_projection_satisfies_native_weaker U A hA parent hparent j source hweak a
    exact ha.2 _ hmem
  · exact href a

end ImpDichotomy.CSP.ScopedInstance
