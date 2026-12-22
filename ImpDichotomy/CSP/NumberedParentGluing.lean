import ImpDichotomy.CSP.NumberedParentConnectivity
import ImpDichotomy.CSP.ScopedIncidencePaths

/-!
# Parent-copy gluing from actual nonfragmentation

The displayed path premise of the lower-level diagonal lemma is discharged
by the checked incidence-component partition argument. Any two occurring
copies of the same parent in an actual nonfragmented projected witness
are therefore joined at every available current-domain value.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem numbered_projected_same_parent_gluing
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D)
    (hproj : U.IsProjectedSubinstance C.numberedSystem.toScoped) (hnf : ¬U.IsFragmented)
    {y y' : U.vars} (hy : U.Occurs y.val) (hy' : U.Occurs y'.val)
    (e : C.numberedParent y.val = C.numberedParent y'.val)
    (a : D) (ha : a ∈ U.domains y.val) : U.ValueConnected (y.val, a) (y'.val, a) := by
  obtain ⟨path⟩ := U.native_path_of_not_fragmented
    ((S.stages 0).copy (fun z => (C.numberedParent z).val)) hnf hy hy'
  exact S.numbered_projected_valueConnected_of_same_parent hcycle C U hproj path e a ha

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
