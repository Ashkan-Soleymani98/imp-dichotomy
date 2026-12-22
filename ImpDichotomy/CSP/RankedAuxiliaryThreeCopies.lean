import ImpDichotomy.CSP.AuxiliaryFamilyThreeCopies
import ImpDichotomy.CSP.NativeOneStepStrategies
import ImpDichotomy.CSP.InductionHypothesisBounds

/-!
# Discharging the actual T3 three-copy obligations at the original induction bound

The actual proper minimal reduction constructs the one-step source
strategy. Its final rank is strictly below the current initial rank, so
the existing smaller nonlinear IH applies. No source strategy, rank
certificate, or copied-replacement UNSAT premise is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k bound : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

set_option maxHeartbeats 2000000 in
theorem auxiliaryFamilyThreeCopyUnsat_of_ranked_earlier_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (h97 : SmallerNonlinearIH v bound)
    (root : Fin m) (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index) :
    AuxiliaryFamilyThreeCopyUnsat F (A := A) (B := B) root (by omega) hcycle r i := by
  obtain ⟨source,hsource,_,_,hfinal,hrank⟩ :=
    exists_oneStep_minimal_strategy_of_crucial_disconnected hmin hproper hBne hone hinj hcycle hcr F hnot
  have hsmall := (hmin.domainRank_lt hproper hw hk).trans_le hbound
  have h97source : SmallerNonlinearIH v (source.profileRank (Fin.last source.length)+1) := by
    apply h97.mono
    rw [hrank]
    omega
  exact auxiliaryFamilyThreeCopyUnsat_of_earlier_nonlinear_source F hmin hw hk hinj hcycle hirr
    source hsource hfinal h97source root r i hsub
    (F.component_restrictedSolutions_nonempty_of_crucial_not_connected hcr hnot root)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
