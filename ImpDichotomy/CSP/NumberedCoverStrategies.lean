import ImpDichotomy.CSP.NumberedExpandedCovers
import ImpDichotomy.CSP.ExpandedCoverStrategies
import ImpDichotomy.CSP.ExpandedCoverCycles
import ImpDichotomy.CSP.NativeScopedPaths
import ImpDichotomy.CSP.MinimalDomainProfiles

/-!
# Actual numbered scoped cover strategies and unchanged domain profiles

The new variable type is a literal Fin. All stage domains are the actual
parent domains, all four minimality certificates transfer, and properness
comes from the constructed onto parent map. Thus the distinct-domain rank
is exactly unchanged by copying and numbering.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

noncomputable def numberedCoverStrategy (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (honto : Function.Surjective C.parent) : ReductionStrategy C.numberedSystem.toScoped w :=
  S.expandedCoverStrategy C.numberedParent C.numberedSystem C.numbered_cover
    (C.numberedParent_surjective honto)

theorem numberedCoverStrategy_minimal (S : ReductionStrategy P w) (hmin : S.IsMinimal)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (honto : Function.Surjective C.parent) : (S.numberedCoverStrategy C honto).IsMinimal :=
  S.expandedCoverStrategy_minimal hmin C.numberedParent C.numberedSystem C.numbered_cover
    (C.numberedParent_surjective honto)

theorem numberedCoverStrategy_profileRank (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (honto : Function.Surjective C.parent) (j : Fin (S.length + 1)) :
    (S.numberedCoverStrategy C honto).profileRank j = S.profileRank j := by
  apply DomainProfile.domainRank_reindex_eq P.vars Finset.univ
    (fun y => (C.numberedParent y).val) (S.stages j).domains
  · exact fun y _ => (C.numberedParent y).property
  · intro x hx
    obtain ⟨y, hy⟩ := C.numberedParent_surjective honto ⟨x, hx⟩
    exact ⟨y, Finset.mem_univ _, congrArg Subtype.val hy⟩

theorem numberedCoverStrategy_constraints_closed (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0))) :
    ∀ c ∈ C.numberedSystem.toScoped.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)) :=
  C.numberedSystem.toScoped_constraints_closed
    (fun y => (S.stages 0).closed (C.numberedParent y).val) C.numbered_preserved

theorem numberedCoverStrategy_cycle {n : ℕ} {P : ScopedInstance (Fin n) D}
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0))) :
    C.numberedSystem.toScoped.IsCycleConsistent :=
  C.numberedSystem.toScoped_cycleConsistent
    (S.expandedCover_pathCycle hcycle C.numberedParent C.numberedSystem C.numbered_cover)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
