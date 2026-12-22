import ImpDichotomy.CSP.AbsorbingCentralStrategies
import ImpDichotomy.CSP.WNUClassification
import ImpDichotomy.CSP.MinimalLinearClassReduction

/-! # Exhausting the next-stage cases of source 9.8

An actual nontrivial final domain supplies either a proper minimal
nonlinear next reduction or a proper linear kernel. Binary absorbers and
centers use the checked next-step constructions. In their absence, if
every linear kernel were universal, the actual maximal-quotient theorem
produces a proper PC class and the checked PC propagation/minimization
constructs the required nonlinear step.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_next_nonlinear_or_linear_kernel (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hnontrivial : ∃ x∈P.vars, 2≤((S.stages (Fin.last S.length)).domains x).card) :
    (∃ kind, kind≠.linear ∧ ∃ B : ClosedDomains (X := Fin n) w,
      IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) B ∧
      IsProperReduction P (S.stages (Fin.last S.length)) B ∧
      (P.withDomains B.domains).IsOneConsistent ∧ (P.withDomains B.domains).NonemptyDomains) ∨
    ((∀ x∈P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x)) ∧
      (∀ x∈P.vars, NoProperCenter ((S.stages (Fin.last S.length)).operation x)) ∧
      ∃ x∈P.vars, linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤) := by
  classical
  let A := S.stages (Fin.last S.length)
  by_cases hno : ∀ x∈P.vars, NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x)
  · by_cases hlinear : ∃ x∈P.vars, linearKernel (A.operation x)≠⊤
    · exact Or.inr ⟨fun x hx => (hno x hx).1,fun x hx => (hno x hx).2,hlinear⟩
    · left
      obtain ⟨x,hx,hcard⟩ := hnontrivial
      change 2≤(A.domains x).card at hcard
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<(A.domains x).card by omega)
      letI : Nontrivial (A.domains x : Set D) :=
        ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab (congrArg Subtype.val h)⟩⟩
      have hAx : IsSpecialWeakNearUnanimity (A.operation x) :=
        restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
      obtain ⟨c,hmax,hpc|hlin⟩ := exists_maximal_pc_or_linear_quotient_of_no_center
        hAx hr (hno x hx).1 (hno x hx).2
      · have hc : IsPCCongruence c := ⟨hpc,
          NoProperBinaryAbsorber.of_surjective c.quotientHom c.quotientHom_surjective (hno x hx).1,
          NoProperCenter.of_surjective c.quotientHom c.quotientHom_surjective hAx (hno x hx).2⟩
        let a' : (A.domains x : Set D) := ⟨a,ha⟩
        let C : Set (A.domains x : Set D) := {b | c.setoid.r a' b}
        have hC : IsPCSubuniverse (A.operation x) C := hc.class_isPCSubuniverse a'
        have hCne : C.Nonempty := ⟨a',c.setoid.refl a'⟩
        have hCproper : C≠Set.univ := by
          intro hfull
          apply hmax.1
          apply (OperationCongruence.eq_top_iff c).mpr
          intro u v
          have hu : c.setoid.r a' u := by change u∈C; rw [hfull]; exact Set.mem_univ _
          have hv : c.setoid.r a' v := by change v∈C; rw [hfull]; exact Set.mem_univ _
          exact c.setoid.trans (c.setoid.symm hu) hv
        obtain ⟨G,hG,hone,hne,_,hGC⟩ := S.exists_next_pc_at hw hr htables hcycle hno x hx C hC hCne hCproper
        obtain ⟨B,hBG,hmin,honeB,hneB⟩ := S.exists_minimal_nonlinear_reduction hw hr htables hcycle
          G hG hone hne (by decide : ReductionKind.pc≠.linear)
        have hproper : IsProperReduction P A B :=
          proper_reduction_of_coordinate_image_subset A B x hx C hCproper
            (fun d hd => hGC d (hBG x hd))
        exact ⟨.pc,by decide,B,hmin,hproper,honeB,hneB⟩
      · exact (hlinear ⟨x,hx,linearKernel_ne_top_of_proper_linear_congruence c hmax.1 hlin⟩).elim
  · left
    obtain ⟨kind,hkind,B,hmin,hproper,hone,hne⟩ :=
      S.exists_next_minimal_absorbing_central hw hr htables hcycle hno
    have hnonlinear : kind≠.linear := by
      rcases hkind with rfl | rfl <;> decide
    exact ⟨kind,hnonlinear,B,hmin,hproper,hone,hne⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
