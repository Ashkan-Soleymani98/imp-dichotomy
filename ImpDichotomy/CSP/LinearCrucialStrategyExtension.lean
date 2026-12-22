import ImpDichotomy.CSP.WeakenedLinearStrategyExtension

/-! # A crucial constraint remains crucial after the actual linear extension

This is the linear branch of the strategy-lengthening argument in 9.8.
The cruciality statements use the same literal initial domain carriers.
The displayed all-weaker solution is retained by the new classes, and
unsatisfiability follows from their actual inclusion in the old domains.
No smaller-instance theorem is used in this construction.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Relations Heterogeneous

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem exists_smaller_linear_crucial_extension
    (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected)
    (htables : ∀ d∈P.constraints, IsSubuniverse (powerOperation w) (d.table : Set (d.scope → D)))
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter ((S.stages (Fin.last S.length)).operation x))
    (hproper : ∃ x∈P.vars, linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (free : Finset (P.constraints.get selected).scope)
    (hnot : ¬ParallelogramAt (S.coordinateTable (P.constraints.get selected)) (free : Set _)) :
    ∃ T : ReductionStrategy P w, T.IsMinimal ∧ T.length=S.length+1 ∧
      DomainProfile.domainRank P.vars (T.stages (Fin.last T.length)).domains <
        DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains ∧
      (P.domainSystem (S.stages 0)).IsCrucialConstraint
        (P.domainOperations (S.stages 0))
        (fun x => (S.stages 0).relative (T.stages (Fin.last T.length)) x.val) selected := by
  classical
  obtain ⟨α,hafter,hα⟩ := hcr.weakened_solution
  let c := P.constraints.get selected
  have hc : c∈P.constraints := List.get_mem _ selected
  have hweak : α∈(S.nativeConstraint c hc).allWeaker (fun x => (S.stages 0).operation x.val) :=
    hafter.2
  have hothers : ∀ d hd, d≠c → P.Satisfies (fun x => (α x).val) d hd := by
    intro d hd hdc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hd
    apply hafter.1 j
    intro hj
    exact hdc (congrArg (fun j => P.constraints.get j) hj)
  obtain ⟨T,hTmin,hlen,hfinal,hrank⟩ := S.exists_linear_class_extension_of_weakening
    hS hw hr c hc htables α hα hweak hothers hno hnc hproper free hnot
  refine ⟨T,hTmin,hlen,hrank,?_⟩
  refine ⟨hcr.no_dummy,?_,⟨α,hafter,?_⟩⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hold : a∈(P.domainSystem (S.stages 0)).restrictedSolutions
        (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) := by
      refine ⟨ha.1,?_⟩
      intro x
      have hx : (a x).val∈(T.stages (Fin.last T.length)).domains x.val := ha.2 x
      rw [hfinal] at hx
      exact P.linearClassReduction_subset (S.stages (Fin.last S.length))
        (fun x => (α x).val) hα hw.1.1 x.val hx
    rw [hcr.unsatisfiable] at hold
    exact hold
  · intro x
    change (α x).val∈(T.stages (Fin.last T.length)).domains x.val
    rw [hfinal]
    exact P.linearClassReduction_contains (S.stages (Fin.last S.length))
      (fun x => (α x).val) hα hw.1.1 x

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
