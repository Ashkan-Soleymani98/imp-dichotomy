import ImpDichotomy.CSP.AbsorbingCentralStrategies
import ImpDichotomy.CSP.PCTargetSupportedReduction

/-! # Constructing a minimal nonlinear strategy into a supported PC target

The finite absorbing/central saturation is constructed first. If its
last domains are not already inside the target, actual tree propagation
and proved PC persistence supply a final supported PC reduction. Actual
minimal refinement and strategy extension finish the construction.
This is the strategy part of Zhuk Theorem 9.4 once its first class
reduction and supported relative PC target have been constructed.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_minimal_nonlinear_strategy_to_pc_target
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains = P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hne : P.NonemptyDomains) (hnull : P.NullaryFeasible)
    (top : ClosedDomains (X := Fin n) w) (hsubTop : A.subset top)
    (htop : ∀ x ∈ P.vars, IsPCSubuniverse (A.operation x) (A.relative top x))
    (honeTop : (P.withDomains top.domains).IsOneConsistent)
    (hneTop : (P.withDomains top.domains).NonemptyDomains) :
    ∃ S : ReductionStrategy P w, S.IsMinimal ∧ (∀ i, S.kinds i ≠ .linear) ∧
      ∀ x ∈ P.vars, (S.stages (Fin.last S.length)).domains x ⊆ top.domains x := by
  classical
  obtain ⟨S,hmin,hkinds,hno⟩ := exists_absorbing_central_saturation A hA hw hr
    hconstraints hcycle hne hnull
  have hinj : Function.Injective (fun B : ClosedDomains (X := Fin n) w => B.domains) := by
    intro B C h
    cases B
    cases C
    cases h
    rfl
  have hA0 : S.stages 0 = A := hinj (S.initial.trans hA.symm)
  have hpc0 : ∀ x ∈ P.vars,
      IsPCSubuniverse ((S.stages 0).operation x) ((S.stages 0).relative top x) := by
    exact Eq.mp (congrArg (fun B : ClosedDomains (X := Fin n) w =>
      ∀ x ∈ P.vars, IsPCSubuniverse (B.operation x) (B.relative top x)) hA0.symm) htop
  have htopSub0 : (S.stages 0).subset top := by simpa only [hA0] using hsubTop
  have hkNonlinear : ∀ i, S.kinds i ≠ .linear := by
    intro i
    rcases hkinds i with h | h <;> simp only [h, ne_eq, reduceCtorEq, not_false_eq_true]
  by_cases hdone : ∀ x ∈ P.vars, (S.stages (Fin.last S.length)).domains x ⊆ top.domains x
  · exact ⟨S,hmin,hkNonlinear,hdone⟩
  · have hkNotPC : ∀ i, S.kinds i ≠ .pc := by
      intro i
      rcases hkinds i with h | h <;> simp only [h, ne_eq, reduceCtorEq, not_false_eq_true]
    obtain ⟨G,hGtop,hG,honeG,hneG⟩ := S.exists_supported_pc_reduction_to_target hw hr hconstraints
      hkNotPC top hpc0 htopSub0 honeTop hneTop hno
    obtain ⟨H,hHG,hHmin,honeH,hneH⟩ := S.exists_minimal_nonlinear_reduction hw hr hconstraints
      hcycle G hG honeG hneG (by decide : ReductionKind.pc ≠ .linear)
    have hHtop : ∀ x, H.domains x ⊆ top.domains x := fun x => (hHG x).trans (hGtop x)
    have hproper : IsProperReduction P (S.stages (Fin.last S.length)) H := by
      push_neg at hdone
      obtain ⟨x,hx,hnot⟩ := hdone
      obtain ⟨a,ha,hanot⟩ := Finset.not_subset.mp hnot
      refine ⟨x,hx,?_⟩
      intro heq
      exact hanot (hHtop x (heq.symm ▸ ha))
    let T := S.extend .pc H hHmin.1 hproper honeH hneH
    refine ⟨T,S.extend_isMinimal hmin .pc H hHmin.1 hproper honeH hneH hHmin,?_,?_⟩
    · exact S.extend_kinds .pc H hHmin.1 hproper honeH hneH
        (fun k => k ≠ .linear) hkNonlinear (by decide)
    · intro x _
      simpa only [T,extend,Fin.lastCases_last] using hHtop x

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
