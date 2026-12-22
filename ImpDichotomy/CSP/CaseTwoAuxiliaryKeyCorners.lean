import ImpDichotomy.CSP.ActualAuxiliaryKeyCorners
import ImpDichotomy.CSP.DoubleCopyOptimalDiagonals

/-!
# Source Case 2 constructs the actual auxiliary key corners

The actual Case-2 component defect and either of its source branches
derive the optimal diagonal pair internally. Together with the certified
open witness this constructs the actual key family, its selected member,
an actual auxiliary coordinate and a common omitted tuple repairable at
that coordinate and u₂. The remaining parallelogram/bridge argument is
not asserted by this theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

set_option maxHeartbeats 800000 in
theorem case2_exists_actual_auxiliary_key_corners (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) (hBA : A.subset B)
    (hw : IsWeakNearUnanimity v) (harity : 2 ≤ k)
    (hcase : ¬∀ j : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope q)
          (((F.componentSystem root).constraint j).scope q) =
            coordinateFork ((F.componentSystem root).constraint j).relation q)
    (hbranch : (∃ z, (F.componentSystem root).Occurs z ∧ z ∉ F.componentMinVariables root) ∨
      ∃ x : F.componentMinVariables root, ∃ p : OccurrenceAt P x.val,
        p.val.constraint ∉ F.componentConstraints root ∧
        ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val ≤
          F.congruenceAt p)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z)) = ∅)
    (W : CertifiedOpenWitness F root hk hcycle r i (A.relative B)) :
    ∃ K : AuxiliaryKeyFamily F root hk hcycle r i B, ∃ s : K.relations,
      let G := fun z => B.domains (gadgetParent F root hk hcycle r i z)
      let R := (K.cover s).relation G
      ∃ j : Fin (F.outsideRecords root).length, auxiliaryU2 F root ≠ auxiliaryCoordinate F root j ∧
        ∃ a : BoundaryValues G (auxiliaryFreeNames F root), a ∈ R ∧
          Function.update a (auxiliaryCoordinate F root j)
            (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
              (auxiliaryCoordinate F root j)) ∉ R ∧
          ∃ β : BoundaryValues G (auxiliaryFreeNames F root), β ∉ R ∧
            ∃ x : G (auxiliaryU2 F root).val, ∃ y : G (auxiliaryCoordinate F root j).val,
              Function.update β (auxiliaryU2 F root) x ∈ R ∧
              Function.update β (auxiliaryCoordinate F root j) y ∈ R := by
  apply exists_actual_auxiliary_key_corners F root hk hcycle r i hinj hBA hbefore W
  exact open_old_fresh_optimal_pair_case2 F root hk hcycle r i hinj
    (fun x => restrictedOperation_isWeakNearUnanimity (A.closed x) hw) harity hcase hbranch
    W.assignment W.open_solution.1 W.after_solution.1

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
