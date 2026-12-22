import ImpDichotomy.Complexity.AvailableCrucialInstances
import ImpDichotomy.CSP.SameVariableWeakeningCovers
import ImpDichotomy.CSP.ScopedNativePaths

/-! # Derived native algebra, covering and all-weaker guards of actual representatives -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CSP.Heterogeneous CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}
variable (P : CSP.ScopedInstance (Fin n) D) (hbound : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hbound P.domains).constraints.length → Bool)

theorem availableRepresentatives_weaker_original
    (j : Fin (availableRepresentatives (w := w) P hbound raw hraw flags).constraints.length) :
    ∃ i,(((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
      ⟨P.domains,hclosed⟩).constraint j).WeakerOrEquivalent ((P.domainSystem ⟨P.domains,hclosed⟩).constraint i) := by
  dsimp only [availableRepresentatives,CSP.ScopedInstance.domainSystem]
  rw [CrucialRepresentativeMachine.representative_domainConstraint]
  exact poolConstraint_weaker_original P hbound ⟨P.domains,hclosed⟩ _

theorem availableRepresentatives_compatible
    (j : Fin (availableRepresentatives (w := w) P hbound raw hraw flags).constraints.length) :
    (((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
      ⟨P.domains,hclosed⟩).constraint j).Compatible (P.domainOperations ⟨P.domains,hclosed⟩) := by
  dsimp only [availableRepresentatives,CSP.ScopedInstance.domainSystem]
  rw [CrucialRepresentativeMachine.representative_domainConstraint]
  exact poolConstraint_compatible P hbound ⟨P.domains,hclosed⟩ _

theorem availableRepresentatives_expanded : ExpandedCovering (P.domainSystem ⟨P.domains,hclosed⟩) id
    ((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩) :=
  System.expandedCovering_id_of_weaker
    ((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem_scope_injective ⟨P.domains,hclosed⟩)
    (availableRepresentatives_weaker_original P hbound hclosed raw hraw flags)

theorem availableRepresentatives_allWeaker_subdirect
    (hsub : IsSubdirectRelation ((P.domainSystem ⟨P.domains,hclosed⟩).solutionsAfterAllWeakenings
      (P.domainOperations ⟨P.domains,hclosed⟩))) :
    IsSubdirectRelation (((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
      ⟨P.domains,hclosed⟩).solutionsAfterAllWeakenings (P.domainOperations ⟨P.domains,hclosed⟩)) :=
  System.allWeaker_subdirect_of_weaker (availableRepresentatives_weaker_original P hbound hclosed raw hraw flags)
    _ hsub

theorem availableRepresentatives_pathCycle (hne : P.NonemptyDomains) (hcycle : P.IsCycleConsistent) :
    ((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩).IsPathCycleConsistent := by
  letI : ∀ x : P.vars,Nonempty (P.domains x.val : Set D) := fun x =>
    Set.nonempty_coe_sort.mpr (hne x.val x.property)
  exact System.pathCycleConsistent_of_weaker
    (P.domainSystem_scope_injective ⟨P.domains,hclosed⟩)
    ((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem_scope_injective ⟨P.domains,hclosed⟩)
    (availableRepresentatives_weaker_original P hbound hclosed raw hraw flags)
    (P.domainSystem_pathCycle ⟨P.domains,hclosed⟩ hcycle)

end ImpDichotomy.Complexity.LocalWeakeningMachine
