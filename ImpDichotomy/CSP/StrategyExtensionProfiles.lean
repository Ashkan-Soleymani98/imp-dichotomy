import ImpDichotomy.CSP.StrategyExtensions
import ImpDichotomy.CSP.MinimalDomainProfiles

/-! # Exact old stages and their ranks after appending an actual step -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem extend_stage_castSucc (S : ReductionStrategy P w)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) (i : Fin (S.length+1)) :
    (S.extend kind B hstep hproper hone hne).stages i.castSucc=S.stages i := by
  change Fin.lastCases (motive := fun _ => ClosedDomains (X := X) w) B S.stages i.castSucc=S.stages i
  exact Fin.lastCases_castSucc _

variable [Fintype D]

theorem extend_profileRank_castSucc (S : ReductionStrategy P w)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) (i : Fin (S.length+1)) :
    (S.extend kind B hstep hproper hone hne).profileRank i.castSucc=S.profileRank i := by
  change DomainProfile.domainRank P.vars
      ((S.extend kind B hstep hproper hone hne).stages i.castSucc).domains=_
  rw [S.extend_stage_castSucc kind B hstep hproper hone hne i]
  rfl

theorem extend_profileRank_at_base (S : ReductionStrategy P w)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) (base : ℕ) (hb : base≤S.length) :
    (S.extend kind B hstep hproper hone hne).profileRank
      ⟨base,by change base<S.length+1+1; omega⟩=
      S.profileRank ⟨base,Nat.lt_succ_of_le hb⟩ :=
  S.extend_profileRank_castSucc kind B hstep hproper hone hne ⟨base,Nat.lt_succ_of_le hb⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
