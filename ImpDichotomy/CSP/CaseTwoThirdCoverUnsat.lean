import ImpDichotomy.CSP.NonlinearCaseTwoUnsat
import ImpDichotomy.CSP.CertifiedLinearOpenWitnesses

/-!
# T3 Case 2 for all four actual minimal reduction types

All four kinds now construct some certified open witness internally.
The linear case chooses a genuinely nonlinear fork quotient using the
actual failing tuple and one-consistency. The checked finite cover scan
then proves actual T3 unsatisfiability from precisely the literal
auxiliary key-family three-copy obligation.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

theorem exists_some_certified_open_of_minimal_reduction
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3 ≤ k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty) :
    ∃ i : (selectedConstraint F root (by omega) hcycle r).Index,
      Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i (A.relative B)) := by
  classical
  by_cases hlinear : kind=.linear
  · subst kind
    exact exists_some_certified_open_of_minimal_linear F hmin hw.1 (by omega) root hcycle
      r hinj hone hbefore hafter
  · have hkind : kind.IsNonlinear := by cases kind <;> simp_all [ReductionKind.IsNonlinear]
    obtain ⟨j,_⟩ := first_replacement_has_min_argument F root (by omega) hcycle
      (A.relative B) r hbefore hafter
    have hindex : Nonempty (selectedConstraint F root (by omega) hcycle r).Index := by
      rw [selectedConstraint_eq]
      exact ⟨j⟩
    obtain ⟨j⟩ := hindex
    exact ⟨j,exists_certified_open_of_minimal_nonlinear F hmin hkind hw hk root hcycle
      r j hinj hone hbefore hafter⟩

set_option maxHeartbeats 2000000 in
theorem case2_thirdCover_unsatisfiable_of_threeCopyUnsat
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3 ≤ k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q)
    (hcopy : ∀ r : Fin (F.componentList root).length,
      ∀ i : (selectedConstraint F root (by omega) hcycle r).Index,
        AuxiliaryFamilyThreeCopyUnsat F (A := A) (B := B) root (by omega) hcycle r i) :
    (F.thirdCoverSystem root (by omega) hcycle).restrictedSolutions
      (fun y => A.relative B (ComponentCopy.parent (F.componentMinVariables root) y))=∅ := by
  classical
  rcases third_unsatisfiable_or_first_replacement F root (by omega) hcycle (A.relative B)
      (hcr.constraint root).unsatisfiable with h | ⟨r,hbefore,hafter⟩
  · exact h
  · obtain ⟨i,⟨W⟩⟩ := exists_some_certified_open_of_minimal_reduction F hmin hw hk root hcycle
      r hinj hone hbefore hafter
    exact False.elim (false_of_case2_certified_open_of_threeCopyUnsat F hmin hw (by omega)
      root (by omega) hcycle hinj hcr hnot hsub hcase r i hbefore W (hcopy r i))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
