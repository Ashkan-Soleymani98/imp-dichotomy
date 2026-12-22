import ImpDichotomy.CSP.StrategyInitialIdentities

/-! # Prepending one actual proper reduction to a current-domain strategy -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D} {B : ClosedDomains (X := X) w}

def prepend (S : ReductionStrategy (P.withDomains B.domains) w)
    (A : ClosedDomains (X := X) w) (hA : A.domains=P.domains) (kind : ReductionKind)
    (hstep : HasReductionType P kind A (S.stages 0))
    (hproper : IsProperReduction P A (S.stages 0))
    (hone : (P.withDomains A.domains).IsOneConsistent)
    (hne : (P.withDomains A.domains).NonemptyDomains) : ReductionStrategy P w where
  length := S.length+1
  stages := Fin.cons A S.stages
  initial := hA
  kinds := Fin.cons kind S.kinds
  step := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero,Fin.cons_succ] using hstep
    · simpa only [Fin.succ_castSucc,Fin.cons_succ] using S.step j
  proper := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero,Fin.cons_succ] using hproper
    · simpa only [Fin.succ_castSucc,Fin.cons_succ] using S.proper j
  oneConsistent := Fin.cases hone (fun j => S.oneConsistent j)
  nonempty := Fin.cases hne (fun j => S.nonempty j)
  nullary := S.nullary

theorem prepend_minimal (S : ReductionStrategy (P.withDomains B.domains) w)
    (A : ClosedDomains (X := X) w) (hA : A.domains=P.domains) (kind : ReductionKind)
    (hstep : HasReductionType P kind A (S.stages 0))
    (hproper : IsProperReduction P A (S.stages 0))
    (hone : (P.withDomains A.domains).IsOneConsistent)
    (hne : (P.withDomains A.domains).NonemptyDomains)
    (hmin : S.IsMinimal) (hfirst : IsMinimalReductionOfType P kind A (S.stages 0)) :
    (S.prepend A hA kind hstep hproper hone hne).IsMinimal := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [prepend,Fin.cons_zero,Fin.cons_succ] using hfirst
  · simpa only [prepend,Fin.succ_castSucc,Fin.cons_succ] using hmin j

theorem prepend_last_stage (S : ReductionStrategy (P.withDomains B.domains) w)
    (A : ClosedDomains (X := X) w) (hA : A.domains=P.domains) (kind : ReductionKind)
    (hstep : HasReductionType P kind A (S.stages 0))
    (hproper : IsProperReduction P A (S.stages 0))
    (hone : (P.withDomains A.domains).IsOneConsistent)
    (hne : (P.withDomains A.domains).NonemptyDomains) :
    (S.prepend A hA kind hstep hproper hone hne).stages (Fin.last (S.length+1))=
      S.stages (Fin.last S.length) := by
  change (Fin.cons A S.stages : Fin (S.length+2) → ClosedDomains (X := X) w)
    (Fin.last S.length).succ=S.stages (Fin.last S.length)
  exact Fin.cons_succ _ _ _

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
