import ImpDichotomy.Complexity.AllWeakeningPoolNative
import ImpDichotomy.CSP.SameVariableWeakeningCovers

/-! # The actual emitted pool is an expanded weakening of the original instance -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algebra CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem poolInstance_expandedCovering (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w) :
    ExpandedCovering (P.domainSystem A) id ((poolInstance w P hcard A.domains).domainSystem A) :=
  System.expandedCovering_id_of_weaker
    ((poolInstance w P hcard A.domains).domainSystem_scope_injective A)
    (poolConstraint_weaker_original P hcard A)

theorem poolInstance_pathCycle (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (hcycle : (P.domainSystem A).IsPathCycleConsistent) :
    ((poolInstance w P hcard A.domains).domainSystem A).IsPathCycleConsistent := by
  letI : ∀x : P.vars,Nonempty (A.domains x.val : Set D) :=
    fun x => Set.nonempty_coe_sort.mpr (hne x)
  exact (poolInstance_expandedCovering P hcard A).path_cycle (P.domainSystem_scope_injective A) hcycle

theorem poolInstance_allWeaker_subdirect (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hsub : CSP.Relations.IsSubdirectRelation
      ((P.domainSystem A).solutionsAfterAllWeakenings (P.domainOperations A))) :
    CSP.Relations.IsSubdirectRelation
      (((poolInstance w P hcard A.domains).domainSystem A).solutionsAfterAllWeakenings
        (P.domainOperations A)) :=
  System.allWeaker_subdirect_of_weaker (poolConstraint_weaker_original P hcard A) (P.domainOperations A) hsub

end ImpDichotomy.Complexity.LocalWeakeningMachine
