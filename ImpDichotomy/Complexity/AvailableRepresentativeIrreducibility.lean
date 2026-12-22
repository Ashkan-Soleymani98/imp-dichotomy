import ImpDichotomy.Complexity.AvailableRepresentativeGuards
import ImpDichotomy.CSP.ScopedNativeWeakeningIrreducibility

/-! # Actual first-representative scoped output inherits source irreducibility -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}

theorem availableRepresentatives_irreducible (P : CSP.ScopedInstance (Fin n) D) (hbound : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hbound P.domains).constraints.length → Bool)
    (hirr : P.IsIrreducible) : (availableRepresentatives (w := w) P hbound raw hraw flags).IsIrreducible := by
  let Q := availableRepresentatives (w := w) P hbound raw hraw flags
  apply CSP.ScopedInstance.withDomains_irreducible_of_native_weaker P Q P.domains
    (fun x => hne x.val x.property) (Finset.Subset.refl _)
  · intro d hd
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hd
    subst d
    obtain ⟨i,hi⟩ := availableRepresentatives_weaker_original P hbound hclosed raw hraw flags j
    exact ⟨P.constraints.get i,List.get_mem _ i,hi⟩
  · exact hirr

end ImpDichotomy.Complexity.LocalWeakeningMachine
