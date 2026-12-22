import ImpDichotomy.CSP.NumberedProjectedCovers
import ImpDichotomy.CSP.ScopedNativeSupports
import ImpDichotomy.CSP.ScopedNormalization

/-! # Exact scoped value connectivity between equal-parent copies -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem numbered_projected_valueConnected_of_same_parent
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D)
    (hproj : U.IsProjectedSubinstance C.numberedSystem.toScoped)
    {y y' : U.vars}
    (path : Heterogeneous.ConstraintPath
      (U.domainSystem ((S.stages 0).copy (fun z => (C.numberedParent z).val))) y y')
    (e : C.numberedParent y.val = C.numberedParent y'.val)
    (a : D) (ha : a ∈ U.domains y.val) : U.ValueConnected (y.val, a) (y'.val, a) := by
  let A := (S.stages 0).copy (fun z => (C.numberedParent z).val)
  have hdom : ∀ z ∈ U.vars, A.domains z = U.domains z := fun z hz => (hproj.2.1 z hz).symm
  let a' : (A.domains y.val : Set D) := ⟨a, (hdom y.val y.property).symm ▸ ha⟩
  let b' : (A.domains y'.val : Set D) :=
    castValue (A := fun x : P.vars => ((S.stages 0).domains x.val : Set D)) e a'
  have hsup : path.Supports a' b' := S.numbered_projected_parent_diagonal hcycle C U hproj path e a'
  have hlink := U.native_linkedPairs_valueConnected A (a := a') (b := b') ⟨path, hsup⟩
  change (U.withDomains A.domains).ValueConnected (y.val, a) (y'.val, b'.val) at hlink
  have hval : (castValue (A := fun x : P.vars => ((S.stages 0).domains x.val : Set D)) e a').val = a :=
    castValue_subtype_val (A := fun x : P.vars => (S.stages 0).domains x.val) e a'
  change b'.val = a at hval
  rw [hval] at hlink
  exact (U.withDomains_valueConnected_iff A.domains hdom _ _).mp hlink

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
