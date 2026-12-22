import ImpDichotomy.CSP.SplitUnsatInductionStep
import ImpDichotomy.CSP.NativeScopedSystems
import ImpDichotomy.CSP.StructuralFamilyPullbacks

/-! # All four literal minimal-domain cases of the T2 contradiction

The original minimal reduction supplies the actual absorber term, center,
PC minimality or linear class. The only replacement premises below name
the two literal key-family three-copy assertions used by source 9.11.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations AlgebraicReductions ScopedInstance CongruenceMerge

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r→D)→D} {A B : ClosedDomains (X := X) w}
    {P : System X (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem split_unsatisfiable_of_minimal_threeCopyUnsat
    (F : ForkData P (fun x => A.operation x)) {kind : ReductionKind}
    (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    {x : X} (p q : OccurrenceAt P x) (E : Finset (A.domains x : Set D))
    (hE : A.relative B x=(↑E : Set (A.domains x : Set D)))
    (hunsat : P.restrictedSolutions (fun y => A.relative B y)=∅)
    (hnadj : ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q))
    (hcopy : SelectedThreeCopyUnsat (F.congruenceAt p) (F.congruenceAt q)
      (F.splitOtherIntersection p q) E (F.splitBackground p q (fun y => A.relative B y) E))
    (hcopy' : SelectedThreeCopyUnsat (F.congruenceAt q) (F.congruenceAt p)
      (F.splitOtherIntersection p q) E
      (swappedBackground (F.splitBackground p q (fun y => A.relative B y) E))) :
    (F.splitSystem p q).restrictedSolutions
      (fun y => A.relative B (SplitVariable.parent x y))=∅ := by
  have hspecial := restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
  have hfamily := hmin.1.coordinate_family (fun y : X => y) (fun _ => Finset.mem_univ _)
  cases kind with
  | absorbing =>
      obtain ⟨hclosed,term,hterm⟩ := hfamily
      have hbinary : BinaryAbsorbs (A.operation x) Set.univ (A.relative B x) :=
        ⟨Set.subset_univ _,isSubuniverse_univ _,hclosed x,term,hterm x⟩
      rw [hE] at hbinary
      exact F.split_nonlinear_unsatisfiable_of_threeCopyUnsat p q hinj
        (fun y => A.relative B y) E hE hspecial hr (Or.inl hbinary)
        hunsat hnadj hcopy hcopy'
  | central =>
      have hcenter : IsCenter (A.operation x) (A.relative B x) := hfamily x
      rw [hE] at hcenter
      exact F.split_nonlinear_unsatisfiable_of_threeCopyUnsat p q hinj
        (fun y => A.relative B y) E hE hspecial hr (Or.inr (Or.inl hcenter))
        hunsat hnadj hcopy hcopy'
  | pc =>
      have hpc := hmin.2 x (Finset.mem_univ _)
      rw [hE] at hpc
      exact F.split_nonlinear_unsatisfiable_of_threeCopyUnsat p q hinj
        (fun y => A.relative B y) E hE hspecial hr
        (Or.inr (Or.inr ⟨(hmin.1.2 x (Finset.mem_univ _)).2.1,hpc⟩))
        hunsat hnadj hcopy hcopy'
  | linear =>
      have hlinear := hmin.2 x (Finset.mem_univ _)
      rw [hE] at hlinear
      exact F.split_linear_unsatisfiable_of_threeCopyUnsat p q hinj
        (fun y => A.relative B y) E hE hspecial.1 hr hlinear hunsat hnadj hcopy hcopy'

end ImpDichotomy.CSP.Heterogeneous.ForkData
