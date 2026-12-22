import ImpDichotomy.CSP.ScopedNativePaths
import ImpDichotomy.CSP.ActualExpandedCycles

/-! # Actual cycle consistency of native expanded covers of scoped strategies -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D Y : Type} [Fintype D] [DecidableEq D] {r l : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem expandedCover_pathCycle (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (parent : Y → P.vars)
    (Q : Heterogeneous.System Y
      (fun y => ((S.stages 0).domains (parent y).val : Set D)) l)
    (hcover : ExpandedCovering (P.domainSystem (S.stages 0)) parent Q) :
    Q.IsPathCycleConsistent := by
  classical
  letI (x : P.vars) : Nonempty ((S.stages 0).domains x.val : Set D) :=
    ⟨⟨Classical.choose (S.nonempty 0 x.val x.property),
      Classical.choose_spec (S.nonempty 0 x.val x.property)⟩⟩
  have hinitial : P.withDomains (S.stages 0).domains = P := by rw [S.initial]; rfl
  have hbase := P.domainSystem_pathCycle (S.stages 0) (hinitial.symm ▸ hcycle)
  exact hcover.path_cycle (P.domainSystem_scope_injective (S.stages 0)) hbase

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
