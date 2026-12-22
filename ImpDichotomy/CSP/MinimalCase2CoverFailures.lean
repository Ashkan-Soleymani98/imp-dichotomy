import ImpDichotomy.CSP.AuxiliaryCoverFailures
import ImpDichotomy.CSP.MinimalCase2OptimalDiagonals

/-! # The actual source Case 2 cover failures with its alternatives discharged -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

set_option maxHeartbeats 1000000 in
theorem minimal_case2_exists_actual_auxiliary_cover_failures
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (harity : 2≤k)
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ j : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope q)
          (((F.componentSystem root).constraint j).scope q)=
            coordinateFork ((F.componentSystem root).constraint j).relation q)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (W : CertifiedOpenWitness F root hk hcycle r i (A.relative B)) :
    ∃ K : AuxiliaryKeyFamily F root hk hcycle r i B, ∃ s : K.relations,
      let G := fun z => B.domains (gadgetParent F root hk hcycle r i z)
      let R := (K.cover s).relation G
      let U := auxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
      let Δ := diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
      ∃ j : Fin (F.outsideRecords root).length,
        auxiliaryU2 F root ≠ auxiliaryCoordinate F root j ∧
        U ∈ R ∧ Function.update U (auxiliaryU2 F root) (Δ (auxiliaryU2 F root)) ∉ R ∧
        ((U (auxiliaryU2 F root)).val,(Δ (auxiliaryU2 F root)).val) ∈
          subtypeValuePairs (chosenStableCover (selectedFork_irreducible F root hk hcycle r i)) ∧
        ∃ a ∈ R, Function.update a (auxiliaryCoordinate F root j) (Δ (auxiliaryCoordinate F root j)) ∉ R ∧
          ((a (auxiliaryCoordinate F root j)).val,(Δ (auxiliaryCoordinate F root j)).val) ∈
            subtypeValuePairs (chosenStableCover (F.outsideRecords_irreducible root j)) := by
  apply exists_actual_auxiliary_cover_failures F root hk hcycle r i hinj hmin.1.1 hbefore W
  exact minimal_case2_open_old_fresh_optimal_pair F hmin hw harity root hcycle hinj hcr hnot hsub
    hcase r i W

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
