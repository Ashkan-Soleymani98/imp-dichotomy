import ImpDichotomy.CSP.ReductionStrategy

/-! # Appending one actual certified reduction to a finite strategy -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

def extend (S : ReductionStrategy P w) (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) : ReductionStrategy P w where
  length := S.length + 1
  stages := Fin.lastCases B S.stages
  initial := by
    have hz : Fin.lastCases B S.stages (0 : Fin (S.length + 1 + 1)) = S.stages 0 := by
      change Fin.lastCases B S.stages (0 : Fin (S.length + 1)).castSucc = S.stages 0
      exact Fin.lastCases_castSucc _
    rw [hz]
    exact S.initial
  kinds := Fin.lastCases kind S.kinds
  step := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hstep
    · simpa only [Fin.lastCases_castSucc, Fin.succ_castSucc] using S.step j
  proper := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hproper
    · simpa only [Fin.lastCases_castSucc, Fin.succ_castSucc] using S.proper j
  oneConsistent := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using hone
    · simpa only [Fin.lastCases_castSucc] using S.oneConsistent j
  nonempty := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using hne
    · simpa only [Fin.lastCases_castSucc] using S.nonempty j
  nullary := S.nullary

theorem extend_isMinimal (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hmin : IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) B) :
    (S.extend kind B hstep hproper hone hne).IsMinimal := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [extend, Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc] using hmin
  · simpa only [extend, Fin.lastCases_castSucc, Fin.succ_castSucc] using hS j

@[simp] theorem extend_last_stage (S : ReductionStrategy P w)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) :
    (S.extend kind B hstep hproper hone hne).stages (Fin.last (S.length + 1)) = B := by
  simp [extend]

theorem extend_kinds (S : ReductionStrategy P w)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (property : ReductionKind → Prop) (hS : ∀ i, property (S.kinds i)) (hk : property kind) :
    ∀ i, property ((S.extend kind B hstep hproper hone hne).kinds i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [extend, Fin.lastCases_last] using hk
  · simpa only [extend, Fin.lastCases_castSucc] using hS j

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
