import ImpDichotomy.CSP.StrategyExtensions
import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.ReductionStrategyBounds
import ImpDichotomy.CSP.NextAbsorbingAtTyped
import ImpDichotomy.CSP.MinimalNonlinearReduction

/-! # Actual finite absorbing/central strategies ending without either obstruction

The proved next-reduction theorems construct each step. A maximum attained
length exists because every proper step decreases the actual fixed-instance
domain mass. Thus the terminating prefix in Zhuk Theorem 9.4 is constructed,
without a supplied strategy-existence or termination principle.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_next_minimal_absorbing_central (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hbad : ¬∀ x ∈ P.vars,
      NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x)) :
    ∃ kind, (kind = .absorbing ∨ kind = .central) ∧
      ∃ G : ClosedDomains (X := Fin n) w,
        IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) G ∧
        IsProperReduction P (S.stages (Fin.last S.length)) G ∧
        (P.withDomains G.domains).IsOneConsistent ∧
        (P.withDomains G.domains).NonemptyDomains := by
  classical
  push_neg at hbad
  obtain ⟨x,hx,hbad⟩ := hbad
  by_cases hno : NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x)
  · have hnc := hbad hno
    unfold NoProperCenter at hnc
    push_neg at hnc
    obtain ⟨C,hCne,hC,hCproper⟩ := hnc
    obtain ⟨G,hG,hone,hne,hproper,_⟩ := S.exists_next_central_at hw hr hconstraints hcycle
      x hx C hC hCne hCproper
    obtain ⟨H,hHG,hmin,honeH,hneH⟩ := S.exists_minimal_nonlinear_reduction hw hr hconstraints
      hcycle G hG hone hne (by decide : ReductionKind.central ≠ .linear)
    have hproperH : IsProperReduction P (S.stages (Fin.last S.length)) H := by
      obtain ⟨y,hy,hneq⟩ := hproper
      refine ⟨y,hy,?_⟩
      intro heq
      apply hneq
      apply Finset.Subset.antisymm (hG.1 y)
      rw [← heq]
      exact hHG y
    exact ⟨.central,Or.inr rfl,H,hmin,hproperH,honeH,hneH⟩
  · unfold NoProperBinaryAbsorber at hno
    push_neg at hno
    obtain ⟨C,hCne,hC,hCproper⟩ := hno
    obtain ⟨G,hmin,hone,hne,hproper,_⟩ := S.exists_next_absorbing_at hconstraints x hx C hC hCne hCproper
    exact ⟨.absorbing,Or.inl rfl,G,hmin,hproper,hone,hne⟩

theorem exists_absorbing_central_saturation
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains = P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hne : P.NonemptyDomains) (hnull : P.NullaryFeasible) :
    ∃ S : ReductionStrategy P w, S.IsMinimal ∧
      (∀ i, S.kinds i = .absorbing ∨ S.kinds i = .central) ∧
      ∀ x ∈ P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
        NoProperCenter ((S.stages (Fin.last S.length)).operation x) := by
  classical
  let lengths : Set ℕ := {L | ∃ S : ReductionStrategy P w,
    S.IsMinimal ∧ (∀ i, S.kinds i = .absorbing ∨ S.kinds i = .central) ∧ S.length = L}
  have hnonempty : lengths.Nonempty := by
    let S := P.initialStrategy A hA hcycle.oneConsistent hne hnull
    exact ⟨0,S,P.initialStrategy_minimal A hA hcycle.oneConsistent hne hnull,
      (fun i => i.elim0),rfl⟩
  have hfinite : lengths.Finite := by
    apply (Set.finite_Iic (∑ x ∈ P.vars, (P.domains x).card)).subset
    rintro L ⟨S,_,_,rfl⟩
    exact S.length_le_initial_mass
  obtain ⟨L,⟨S,hmin,hkinds,rfl⟩,hmax⟩ := Set.exists_max_image lengths id hfinite hnonempty
  refine ⟨S,hmin,hkinds,?_⟩
  by_contra hbad
  obtain ⟨kind,hkind,G,hG,hproper,honeG,hneG⟩ :=
    S.exists_next_minimal_absorbing_central hw hr hconstraints hcycle hbad
  let T := S.extend kind G hG.1 hproper honeG hneG
  have hTmin : T.IsMinimal := S.extend_isMinimal hmin kind G hG.1 hproper honeG hneG hG
  have hTkinds : ∀ i, T.kinds i = .absorbing ∨ T.kinds i = .central :=
    S.extend_kinds kind G hG.1 hproper honeG hneG
      (fun k => k = .absorbing ∨ k = .central) hkinds hkind
  have hle : S.length + 1 ≤ S.length := hmax (S.length + 1) ⟨T,hTmin,hTkinds,rfl⟩
  omega

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
