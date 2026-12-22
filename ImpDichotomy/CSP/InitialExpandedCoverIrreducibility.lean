import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.NumberedCoverIrreducibility

/-! # Irreducibility of actual expanded covers without a supplied strategy

The zero-length strategy is constructed from the original domains and
feasibility data. Thus the cover theorem applies at an initial instance,
including unused variables and feasible nullary constraints.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem numbered_expandedCover_irreducible
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains = P.domains)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hne : P.NonemptyDomains) (hnull : P.NullaryFeasible)
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A)) :
    C.numberedSystem.toScoped.IsIrreducible := by
  exact (P.initialStrategy A hA hcycle.oneConsistent hne hnull).numberedCoverStrategy_irreducible
    hcycle hirr C

end ImpDichotomy.CSP.ScopedInstance
