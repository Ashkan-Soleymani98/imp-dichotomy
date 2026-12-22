import ImpDichotomy.CSP.CaseTwoFirstBridge
import ImpDichotomy.CSP.CertifiedPCOpenWitnesses

/-!
# Actual nonlinear T3 Case 2 from the concrete three-copy obligation

All three nonlinear reduction types construct their certified open
witness internally. The first actual satisfiable cover replacement is
found by the checked finite scan, and its literal key-cover three-copy
obligation is the only remaining induction input to the bridge argument.
No open-witness or rectangularity principle is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

theorem exists_certified_open_of_minimal_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hkind : kind.IsNonlinear) (hw : IsSpecialWeakNearUnanimity v) (hk : 3 ≤ k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i (A.relative B)) := by
  have hfamily := hmin.1.coordinate_family (fun x : X => x) (fun _ => Finset.mem_univ _)
  have hW : ∀ x,IsSpecialWeakNearUnanimity (A.operation x) := fun x =>
    restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
  let x := parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)
  cases kind with
  | absorbing =>
      obtain ⟨hclosed,term,hterm⟩ := hfamily
      have hD : BinaryAbsorbs (A.operation x) Set.univ (A.relative B x) :=
        ⟨Set.subset_univ _,isSubuniverse_univ _,hclosed x,term,hterm x⟩
      exact exists_certified_open_of_binary_or_center F root hk hcycle r i hinj
        (A.relative B) hone hW (Or.inl hD) hbefore hafter
  | central =>
      exact exists_certified_open_of_binary_or_center F root hk hcycle r i hinj
        (A.relative B) hone hW (Or.inr (hfamily x)) hbefore hafter
  | pc =>
      have htype := hmin.1.2 x (Finset.mem_univ _)
      exact exists_certified_open_of_pc F root hk hcycle r i hinj (A.relative B) hone hW
        htype.1 htype.2.1 htype.2.2 hbefore hafter
  | linear => exact False.elim hkind

set_option maxHeartbeats 2000000 in
theorem false_of_case2_nonlinear_first_cover_of_threeCopyUnsat
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hkind : kind.IsNonlinear) (hw : IsSpecialWeakNearUnanimity v) (hk : 3 ≤ k)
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
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty)
    (hcopy : AuxiliaryFamilyThreeCopyUnsat F (A := A) (B := B) root (by omega) hcycle r i) : False := by
  obtain ⟨W⟩ := exists_certified_open_of_minimal_nonlinear F hmin hkind hw hk root hcycle
    r i hinj hone hbefore hafter
  exact false_of_case2_certified_open_of_threeCopyUnsat F hmin hw (by omega) root (by omega)
    hcycle hinj hcr hnot hsub hcase r i hbefore W hcopy

set_option maxHeartbeats 2000000 in
theorem nonlinear_case2_thirdCover_unsatisfiable_of_threeCopyUnsat
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hkind : kind.IsNonlinear) (hw : IsSpecialWeakNearUnanimity v) (hk : 3 ≤ k)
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
  · obtain ⟨i,_⟩ := first_replacement_has_min_argument F root (by omega) hcycle
      (A.relative B) r hbefore hafter
    have hindex : Nonempty (selectedConstraint F root (by omega) hcycle r).Index := by
      rw [selectedConstraint_eq]
      exact ⟨i⟩
    obtain ⟨j⟩ := hindex
    exact False.elim (false_of_case2_nonlinear_first_cover_of_threeCopyUnsat F hmin hkind hw hk
      root hcycle hinj hone hcr hnot hsub hcase r j hbefore hafter (hcopy r j))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
