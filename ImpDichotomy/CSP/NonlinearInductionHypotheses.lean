import ImpDichotomy.CSP.ActiveDomainProfiles
import ImpDichotomy.CSP.ScopedMinimalIrreducibility

/-! # The literal smaller-profile induction hypothesis for source 9.7

This is a named statement of the smaller-instance induction hypothesis,
not an axiom or an already proved preservation theorem. Every use must
provide a strict actual domain-rank inequality. The simultaneous source
9.6--9.9 induction remains responsible for discharging this hypothesis.
It quantifies actual scoped instances, finite domain families, actual
one-consistency, and actual solution sets.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

def SmallerNonlinearIH (w : (Fin r → D) → D) (bound : ℕ) : Prop :=
  ∀ {n : ℕ} (P : ScopedInstance (Fin n) D)
    (A B : ClosedDomains (X := Fin n) w) (kind : ReductionKind),
    DomainProfile.domainRank P.vars A.domains < bound → kind≠.linear →
    HasReductionType P kind A B → A.domains=P.domains →
    (∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) →
    P.IsCycleConsistent → P.IsIrreducible →
    (P.withDomains B.domains).NonemptyDomains → (P.withDomains B.domains).IsOneConsistent →
    P.Solutions.Nonempty → (P.withDomains B.domains).Solutions.Nonempty

end ImpDichotomy.CSP.ScopedInstance
