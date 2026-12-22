import ImpDichotomy.CSP.NumberedCoverStrategies
import ImpDichotomy.CSP.NativePhysicalCovers
import ImpDichotomy.CSP.ProjectedNativeCovers
import ImpDichotomy.CSP.ExpandedParentDiagonals

/-!
# Actual projected counterexamples inherit the original cover parent

Compose the literal numbered cover, its physical scoped conversion, and
the actual projected-subinstance cover. Source cycle consistency then
gives diagonal supports between any copied variables with equal original
parents. This discharges the path-gluing premise used in source 6.1 for
every actual projected witness, not just for the unprojected cover.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem numbered_projected_cover (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D)
    (hproj : U.IsProjectedSubinstance C.numberedSystem.toScoped) :
    ExpandedCovering (P.domainSystem (S.stages 0))
      (fun y : U.vars => C.numberedParent y.val)
      (U.domainSystem ((S.stages 0).copy (fun y => (C.numberedParent y).val))) := by
  let A := (S.stages 0).copy (fun y => (C.numberedParent y).val)
  have hphysical := C.numberedSystem.toScoped_domainSystem_cover A
  have hprojected := U.projected_domainSystem_cover C.numberedSystem.toScoped hproj A rfl
  exact C.numbered_cover.trans (hphysical.trans hprojected)

theorem numbered_projected_parent_diagonal (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D)
    (hproj : U.IsProjectedSubinstance C.numberedSystem.toScoped)
    {y y' : U.vars}
    (path : Heterogeneous.ConstraintPath
      (U.domainSystem ((S.stages 0).copy (fun z => (C.numberedParent z).val))) y y')
    (e : C.numberedParent y.val = C.numberedParent y'.val)
    (a : ((S.stages 0).domains (C.numberedParent y.val).val : Set D)) :
    path.Supports a (castValue (A := fun x : P.vars => ((S.stages 0).domains x.val : Set D)) e a) := by
  classical
  letI (x : P.vars) : Nonempty ((S.stages 0).domains x.val : Set D) :=
    ⟨⟨Classical.choose (S.nonempty 0 x.val x.property),
      Classical.choose_spec (S.nonempty 0 x.val x.property)⟩⟩
  have hinitial : P.withDomains (S.stages 0).domains = P := by rw [S.initial]; rfl
  have hbase := P.domainSystem_pathCycle (S.stages 0) (hinitial.symm ▸ hcycle)
  exact (S.numbered_projected_cover C U hproj).path_supports_parent_diagonal
    (P.domainSystem_scope_injective (S.stages 0)) hbase path e a

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
