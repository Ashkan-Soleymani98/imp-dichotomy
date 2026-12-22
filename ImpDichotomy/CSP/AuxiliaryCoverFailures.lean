import ImpDichotomy.CSP.ActualAuxiliaryKeyCorners
import ImpDichotomy.CSP.RestrictedValueTableStability

/-!
# Both actual least-cover failures in the selected auxiliary key cover

The first failure comes from the displayed off-diagonal/diagonal pair.
The second comes from the first actual auxiliary-coordinate crossing.
Their δ* and σ_j* pairs are retained, with actual subtype witnesses, as
required by source 8.23.  No rectangularity is asserted here.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

set_option maxHeartbeats 1000000 in
theorem exists_actual_auxiliary_cover_failures (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ s,Function.Injective (P.constraint s).scope) (hBA : A.subset B)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (W : CertifiedOpenWitness F root hk hcycle r i (A.relative B))
    (hdiag : ((gadgetOriginalRead F root hk hcycle r i W.assignment
        (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      gadgetOriginalRead F root hk hcycle r i W.assignment
        (parent F root ((selectedConstraint F root hk hcycle r).scope i))),
      (W.assignment (.inr 1),W.assignment (.inr 1))) ∈ selectedAlignedBridge F root hk hcycle r i) :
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
  classical
  have hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty := ⟨_,W.after_solution⟩
  obtain ⟨K⟩ := auxiliaryBody_exists_keyFamily F root hk hcycle r i hinj hBA hbefore hafter
  obtain ⟨s,hmissing,hopen⟩ := keyFamily_omits_diagonal_of_open F root hk hcycle r i hBA K
    W.assignment W.open_solution.2 W.open_solution.1
  let G := fun z => B.domains (gadgetParent F root hk hcycle r i z)
  let R := (K.cover s).relation G
  let U := auxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
  let Δ := diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
  let C := collapsedAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
  have hC : C ∈ R := collapsedAuxiliaryBoundary_mem_cover F root hk hcycle r i
    W.assignment W.open_solution.2 (open_old_component_solution F root hk hcycle r i
      W.assignment W.open_solution.1) hdiag (K.cover s)
  obtain ⟨j,hcross,hfail,hvalue⟩ := TupleCrossing.first_entry (auxiliaryCoordinate F root)
    (auxiliaryCoordinate_injective F root) R Δ C
    (auxiliaryDiagonal_eq_collapsed_outside_auxiliary F root hk hcycle r i W.assignment W.open_solution.2)
    hmissing hC
  have hleftfailure : Function.update U (auxiliaryU2 F root) (Δ (auxiliaryU2 F root)) ∉ R := by
    rw [show U = Function.update Δ (auxiliaryU2 F root) (U (auxiliaryU2 F root)) from
      auxiliaryBoundaryTuple_eq_update_diagonal F root hk hcycle r i W.assignment W.open_solution.2]
    rw [Function.update_idem,Function.update_eq_self]
    exact hmissing
  have hleftpair : ((U (auxiliaryU2 F root)).val,(Δ (auxiliaryU2 F root)).val) ∈
      subtypeValuePairs (chosenStableCover (selectedFork_irreducible F root hk hcycle r i)) := by
    refine ⟨(W.assignment (.inr 2),W.assignment (.inr 1)),?_,rfl⟩
    exact chosenStableCover_symm (selectedFork_irreducible F root hk hcycle r i)
      (open_fresh_pair_in_cover F root hk hcycle r i W.assignment W.open_solution.1)
  let a := TupleCrossing.prefixTuple (auxiliaryCoordinate F root) Δ C (j.val+1)
  have hrightpair : ((a (auxiliaryCoordinate F root j)).val,(Δ (auxiliaryCoordinate F root j)).val) ∈
      subtypeValuePairs (chosenStableCover (F.outsideRecords_irreducible root j)) := by
    change ((TupleCrossing.prefixTuple (auxiliaryCoordinate F root) Δ C (j.val+1)
      (auxiliaryCoordinate F root j)).val,(Δ (auxiliaryCoordinate F root j)).val) ∈ _
    rw [hvalue]
    refine ⟨(W.assignment (.inl (.inl ((F.outsideRecords root).get j).1.val)),
      W.assignment (.inl (.inr (.inr j)))),?_,rfl⟩
    exact chosenStableCover_symm (F.outsideRecords_irreducible root j)
      (open_auxiliary_cover_pair F root hk hcycle r i W.assignment W.open_solution.1 j)
  have hne : auxiliaryU2 F root ≠ auxiliaryCoordinate F root j := by
    intro h
    exact Sum.noConfusion (congrArg Subtype.val h)
  exact ⟨K,s,j,hne,hopen,hleftfailure,hleftpair,a,hcross,hfail,hrightpair⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
