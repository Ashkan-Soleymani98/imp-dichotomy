import ImpDichotomy.Complexity.AvailableRepresentativeIrreducibility
import ImpDichotomy.CSP.NativeCanonicalCoverIrreducibility
import ImpDichotomy.CSP.InitialStrategies

/-! # Actual native representative irreducibility from the original physical source -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}

theorem availableRepresentatives_native_irreducible
    (P : CSP.ScopedInstance (Fin n) D) (hbound : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hnull : P.NullaryFeasible)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hbound P.domains).constraints.length → Bool) :
    ((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩).toScoped.IsIrreducible := by
  let A : ClosedDomains (X := Fin n) w := ⟨P.domains,hclosed⟩
  let S := P.initialStrategy A rfl hcycle.oneConsistent hne hnull
  let C : NativeCanonicalCover P (S.stages 0) := {
    Variables := P.vars
    finite := inferInstance
    decidableEq := inferInstance
    parent := id
    count := (availableRepresentatives (w := w) P hbound raw hraw flags).constraints.length
    system := (availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem A
    covering := availableRepresentatives_expanded P hbound hclosed raw hraw flags
  }
  exact S.canonicalCoverStrategy_irreducible (P.domainSystem_pathCycle A hcycle) hirr C

end ImpDichotomy.Complexity.LocalWeakeningMachine
