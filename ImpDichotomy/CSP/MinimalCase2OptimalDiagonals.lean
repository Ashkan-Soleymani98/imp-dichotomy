import ImpDichotomy.CSP.MinimalComponentCase2Branches
import ImpDichotomy.CSP.DoubleCopyOptimalDiagonals
import ImpDichotomy.CSP.CertifiedGuardedOpenWitnesses

/-!
# Source 2322--25 with the Case 2 alternatives discharged

For an actual minimal reduction of a disconnected crucial instance,
ambient component subdirectness gives reduced component subdirectness by
source 8.5. The preliminary linked repair proves that Case 2 must have
either a non-MinVar occurrence or a genuine bad outside congruence. The
actual certified open witness then supplies both the open row and its
retained after-cover row. Thus no local optimal-pair, source-subcase, or
reduced-subdirectness premise remains in the final diagonal conclusion.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index] (F : ForkData P (fun x => A.operation x))

theorem minimal_case2_open_old_fresh_optimal_pair
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ j : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope q)
            (((F.componentSystem root).constraint j).scope q)=
          coordinateFork ((F.componentSystem root).constraint j).relation q)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (lt_of_lt_of_le (Nat.succ_pos 1) hk) hcycle r).Index)
    (W : CertifiedOpenWitness F root (lt_of_lt_of_le (Nat.succ_pos 1) hk) hcycle r i (A.relative B)) :
    ((oldRead F root (BridgeInsertion.oldRead _ _ _ W.assignment)
        (parent F root ((selectedConstraint F root (lt_of_lt_of_le (Nat.succ_pos 1) hk) hcycle r).scope i)),
      oldRead F root (BridgeInsertion.oldRead _ _ _ W.assignment)
        (parent F root ((selectedConstraint F root (lt_of_lt_of_le (Nat.succ_pos 1) hk) hcycle r).scope i))),
      (W.assignment (.inr 1),W.assignment (.inr 1)))∈
        selectedAlignedBridge F root (lt_of_lt_of_le (Nat.succ_pos 1) hk) hcycle r i := by
  have hbranch := F.minimal_case2_branch hmin hw hk root hcycle hinj hcr hnot hsub hcase
  exact open_old_fresh_optimal_pair_case2 F root (lt_of_lt_of_le (Nat.succ_pos 1) hk) hcycle r i hinj
    (fun x => restrictedOperation_isWeakNearUnanimity (A.closed x) hw.1) hk hcase hbranch
    W.assignment W.open_solution.1 W.after_solution.1

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
