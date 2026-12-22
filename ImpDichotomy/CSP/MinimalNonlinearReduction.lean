import ImpDichotomy.CSP.MinimalCentralPCReduction
import ImpDichotomy.CSP.MinimalAbsorbingAdapter

/-! # Zhuk Theorem 9.3: actual minimal reductions of every nonlinear type -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_minimal_nonlinear_reduction (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    {kind : ReductionKind} (top : ClosedDomains (X := Fin n) w)
    (htop : HasReductionType P kind (S.stages (Fin.last S.length)) top)
    (htopSupported : (P.withDomains top.domains).IsOneConsistent)
    (htopNe : (P.withDomains top.domains).NonemptyDomains) (hkind : kind ≠ .linear) :
    ∃ G : ClosedDomains (X := Fin n) w,
      (∀ x, G.domains x ⊆ top.domains x) ∧
      IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  cases kind with
  | absorbing => exact S.exists_minimal_absorbing_of_type hconstraints top htop htopNe
  | central =>
      exact S.exists_minimal_central_pc_reduction hw hr hconstraints hcycle top htop
        htopSupported htopNe (by decide) hkind
  | pc =>
      exact S.exists_minimal_central_pc_reduction hw hr hconstraints hcycle top htop
        htopSupported htopNe (by decide) hkind
  | linear => exact (hkind rfl).elim

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
