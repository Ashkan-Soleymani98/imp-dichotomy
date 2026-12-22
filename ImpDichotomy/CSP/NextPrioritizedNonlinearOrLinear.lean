import ImpDichotomy.CSP.NextNonlinearOrLinearKernel

/-!
# A global priority choice before entering a linear phase

Any proper binary absorber takes priority over every center. A center is
chosen only when all current algebras are binary-absorber-free. In the
absence of both obstructions, linear capability is checked at every
nontrivial current domain. A domain failing that check has a universal
linear kernel; its actual maximal quotient must be PC, yielding a proper
PC reduction. No minimality of the preceding strategy is assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_next_prioritized_nonlinear_or_all_linear_kernels (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) :
    (∃ B : ClosedDomains (X := Fin n) w,
      IsMinimalReductionOfType P .absorbing (S.stages (Fin.last S.length)) B ∧
      IsProperReduction P (S.stages (Fin.last S.length)) B ∧
      (P.withDomains B.domains).IsOneConsistent ∧ (P.withDomains B.domains).NonemptyDomains) ∨
    ((∀ x∈P.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x)) ∧
      ∃ B : ClosedDomains (X := Fin n) w,
      IsMinimalReductionOfType P .central (S.stages (Fin.last S.length)) B ∧
      IsProperReduction P (S.stages (Fin.last S.length)) B ∧
      (P.withDomains B.domains).IsOneConsistent ∧ (P.withDomains B.domains).NonemptyDomains) ∨
    ((∀ x∈P.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x)) ∧
      ∃ B : ClosedDomains (X := Fin n) w,
      IsMinimalReductionOfType P .pc (S.stages (Fin.last S.length)) B ∧
      IsProperReduction P (S.stages (Fin.last S.length)) B ∧
      (P.withDomains B.domains).IsOneConsistent ∧ (P.withDomains B.domains).NonemptyDomains) ∨
    ((∀ x∈P.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x)) ∧
      ∀ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card →
        linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤) := by
  classical
  let A:=S.stages (Fin.last S.length)
  by_cases hno : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x)
  · right
    by_cases hnc : ∀ x∈P.vars,NoProperCenter (A.operation x)
    · right
      have hnoBC : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x):=
        fun x hx => ⟨hno x hx,hnc x hx⟩
      by_cases hlinear : ∀ x∈P.vars,1<(A.domains x).card → linearKernel (A.operation x)≠⊤
      · exact Or.inr ⟨hnoBC,hlinear⟩
      · left
        refine ⟨hnoBC,?_⟩
        push_neg at hlinear
        obtain ⟨x,hx,hcard,hkernel⟩:=hlinear
        obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hcard
        letI : Nontrivial (A.domains x : Set D):=
          ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab (congrArg Subtype.val h)⟩⟩
        have hAx : IsSpecialWeakNearUnanimity (A.operation x):=
          restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
        obtain ⟨c,hmax,hpc|hlin⟩:=exists_maximal_pc_or_linear_quotient_of_no_center
          hAx hr (hno x hx) (hnc x hx)
        · have hc : IsPCCongruence c:=⟨hpc,
            NoProperBinaryAbsorber.of_surjective c.quotientHom c.quotientHom_surjective (hno x hx),
            NoProperCenter.of_surjective c.quotientHom c.quotientHom_surjective hAx (hnc x hx)⟩
          let a' : (A.domains x : Set D):=⟨a,ha⟩
          let C : Set (A.domains x : Set D):={b | c.setoid.r a' b}
          have hC : IsPCSubuniverse (A.operation x) C:=hc.class_isPCSubuniverse a'
          have hCne : C.Nonempty:=⟨a',c.setoid.refl a'⟩
          have hCproper : C≠Set.univ := by
            intro hfull
            apply hmax.1
            apply (OperationCongruence.eq_top_iff c).mpr
            intro u v
            have hu : c.setoid.r a' u:=by change u∈C; rw [hfull]; exact Set.mem_univ _
            have hv : c.setoid.r a' v:=by change v∈C; rw [hfull]; exact Set.mem_univ _
            exact c.setoid.trans (c.setoid.symm hu) hv
          obtain ⟨G,hG,hone,hne,_,hGC⟩:=S.exists_next_pc_at hw hr htables hcycle hnoBC
            x hx C hC hCne hCproper
          obtain ⟨B,hBG,hmin,honeB,hneB⟩:=S.exists_minimal_nonlinear_reduction hw hr htables hcycle
            G hG hone hne (by decide : ReductionKind.pc≠.linear)
          have hproper : IsProperReduction P A B:=
            proper_reduction_of_coordinate_image_subset A B x hx C hCproper
              (fun d hd => hGC d (hBG x hd))
          exact ⟨B,hmin,hproper,honeB,hneB⟩
        · exact (linearKernel_ne_top_of_proper_linear_congruence c hmax.1 hlin hkernel).elim
    · left
      refine ⟨hno,?_⟩
      push_neg at hnc
      obtain ⟨x,hx,hnc⟩:=hnc
      unfold NoProperCenter at hnc
      push_neg at hnc
      obtain ⟨C,hCne,hC,hCproper⟩:=hnc
      obtain ⟨G,hG,hone,hne,_,hGC⟩:=S.exists_next_central_at hw hr htables hcycle
        x hx C hC hCne hCproper
      obtain ⟨B,hBG,hmin,honeB,hneB⟩:=S.exists_minimal_nonlinear_reduction hw hr htables hcycle
        G hG hone hne (by decide : ReductionKind.central≠.linear)
      have hproper : IsProperReduction P A B:=
        proper_reduction_of_coordinate_image_subset A B x hx C hCproper
          (fun d hd => hGC d (hBG x hd))
      exact ⟨B,hmin,hproper,honeB,hneB⟩
  · left
    push_neg at hno
    obtain ⟨x,hx,hno⟩:=hno
    unfold NoProperBinaryAbsorber at hno
    push_neg at hno
    obtain ⟨C,hCne,hC,hCproper⟩:=hno
    obtain ⟨B,hmin,hone,hne,hproper,_⟩:=S.exists_next_absorbing_at htables x hx C hC hCne hCproper
    exact ⟨B,hmin,hproper,hone,hne⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
