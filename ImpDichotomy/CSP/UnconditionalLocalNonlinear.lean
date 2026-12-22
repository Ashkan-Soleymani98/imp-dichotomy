import ImpDichotomy.CSP.LocalNonlinearDomainBounds
import ImpDichotomy.CSP.SourceNineTheorems

/-! # Exact one-domain nonlinear preservation without induction hypotheses -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem HasLocalNonlinearChoice.single_domain_solutions_iff_unconditional
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains=P.domains)
    (kind : ReductionKind) (x : Fin n) (hx : x∈P.vars) (B : Finset D)
    (hB : B⊆A.domains x) (hBne : B.Nonempty) (hBproper : B≠A.domains x)
    (choice : HasLocalNonlinearChoice (P := P) A kind x B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
 :
    (P.withDomains (Function.update A.domains x B)).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  exact choice.single_domain_solutions_iff A hA kind x hx B hB hBne hBproper hw (by omega)
    htables hcycle hirr
    (sourceNine_nonlinear_bounds hw hr (DomainProfile.domainRank P.vars A.domains+1))

end ImpDichotomy.CSP.ScopedInstance
