import ImpDichotomy.CSP.ReductionStrategy

/-! # Equality of the literal initial domains of strategies on one instance -/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D}

theorem ClosedDomains.eq_of_domains_eq (A B : ClosedDomains (X := X) w)
    (h : A.domains=B.domains) : A=B := by
  cases A
  cases B
  cases h
  rfl

namespace ReductionStrategy

theorem initial_stage_eq {P : ScopedInstance X D} (S T : ReductionStrategy P w) :
    S.stages 0=T.stages 0 :=
  ClosedDomains.eq_of_domains_eq _ _ (S.initial.trans T.initial.symm)

end ReductionStrategy
end ImpDichotomy.CSP.ScopedInstance
