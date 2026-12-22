import ImpDichotomy.CSP.LocalNonlinearDomainBounds
import ImpDichotomy.CSP.SourceNineWellFoundedAssembly

/-! # Main-loop local nonlinear correctness from the connected-cover construction

The joint well-founded theorem discharges every nonlinear IH used by the
single-coordinate restriction theorem. The only remaining mathematical
input is the actual connected-cover step, whose local T2/T3 adapters are
separate; it is not introduced as an axiom.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem HasLocalNonlinearChoice.single_domain_solutions_iff_of_connected_steps
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains=P.domains)
    (kind : ReductionKind) (x : Fin n) (hx : x∈P.vars) (B : Finset D)
    (hB : B⊆A.domains x) (hBne : B.Nonempty) (hBproper : B≠A.domains x)
    (choice : HasLocalNonlinearChoice (P := P) A kind x B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) :
    (P.withDomains (Function.update A.domains x B)).Solutions.Nonempty ↔ P.Solutions.Nonempty :=
  choice.single_domain_solutions_iff A hA kind x hx B hB hBne hBproper hw hr htables hcycle hirr
    (sourceNine_joint_bounds_of_connected_cover_steps hw hr connectedStep
      (DomainProfile.domainRank P.vars A.domains)).1

end ImpDichotomy.CSP.ScopedInstance
