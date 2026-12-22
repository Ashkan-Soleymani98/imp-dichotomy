import ImpDichotomy.CSP.RankedAuxiliaryThreeCopies
import ImpDichotomy.CSP.CaseTwoThirdCoverUnsat
import ImpDichotomy.CSP.ThirdNormalizedSuccessors

/-! # The actual T3 system is unsatisfiable using only the smaller nonlinear IH -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k bound : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

set_option maxHeartbeats 2000000 in
theorem case2_thirdCover_unsatisfiable_of_ranked_earlier_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (h97 : SmallerNonlinearIH v bound)
    (root : Fin m) (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q) :
    (F.thirdCoverSystem root (by omega) hcycle).restrictedSolutions
      (fun y => A.relative B (ComponentCopy.parent (F.componentMinVariables root) y))=∅ := by
  apply case2_thirdCover_unsatisfiable_of_threeCopyUnsat F hmin hw hk root hcycle hinj hone hcr hnot hsub hcase
  intro r i
  exact auxiliaryFamilyThreeCopyUnsat_of_ranked_earlier_nonlinear F hmin hproper hw (by omega)
    hbound hBne hone hinj hcycle hirr hcr hnot h97 root hsub r i

set_option maxHeartbeats 2000000 in
theorem thirdCover_unsatisfiable_of_ranked_earlier_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (h97 : SmallerNonlinearIH v bound)
    (root : Fin m) (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hminne : (F.componentMinVariables root).Nonempty) (hadj : F.MinimalCongruencesAdjacent) :
    (F.thirdCoverSystem root (by omega) hcycle).restrictedSolutions
      (fun y => A.relative B (ComponentCopy.parent (F.componentMinVariables root) y))=∅ := by
  classical
  letI (x : X) : Nonempty (A.domains x : Set D) := by
    obtain ⟨a,ha⟩ := hBne x
    exact ⟨⟨a,hmin.1.1 x ha⟩⟩
  by_cases hlinked : ∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q
  · exact F.thirdCover_binary_unsatisfiable root (by omega) hcycle hinj hlinked
      (fun s q => hadj (((F.componentSystem root).constraint s).scope q)) hone hcr hminne
  · exact case2_thirdCover_unsatisfiable_of_ranked_earlier_nonlinear F hmin hproper hw hk
      hbound hBne hone hinj hcycle hirr hcr hnot h97 root hsub hlinked

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
