import ImpDichotomy.CSP.LinearBoundaryCompletion
import ImpDichotomy.CSP.DomainProfileOrder

/-!
# Mixed projection completion need not lower the distinct-domain rank

This is a counterexample to a proposed bookkeeping inference, not to
source 9.9. The parity body's boundary is restricted to zero while both
internal images remain full. The actual completed domains are coordinatewise
smaller, but their distinct-domain rank increases. The nonlinear branch
of the full 9.9 induction therefore needs a separate rank justification.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.MixedDomainRankExample

def parity : Set (Fin 3 → Bool) := {a | xor (xor (a 0) (a 1)) (a 2)=false}
def zero : ∀ i : Fin 3,Set Bool := fun _ => {b | b=false}
def oldDomains : Fin 3 → Finset Bool := fun _ => Finset.univ
def mixedDomains : Fin 3 → Finset Bool := fun i => if i=0 then {false} else Finset.univ

theorem internal_one (b : Bool) : b∈boundaryCompletion parity {0} zero 1 := by
  change ∃ row : Fin 3 → Bool,
    xor (xor (row 0) (row 1)) (row 2)=false ∧
      (∀ i : Fin 3,row i∈boundaryRestriction {0} zero i) ∧ row 1=b
  refine ⟨![false,b,b],?_,?_,rfl⟩
  · cases b <;> rfl
  · intro i
    fin_cases i <;> simp [boundaryRestriction,zero]

theorem internal_two (b : Bool) : b∈boundaryCompletion parity {0} zero 2 := by
  change ∃ row : Fin 3 → Bool,
    xor (xor (row 0) (row 1)) (row 2)=false ∧
      (∀ i : Fin 3,row i∈boundaryRestriction {0} zero i) ∧ row 2=b
  refine ⟨![false,b,b],?_,?_,rfl⟩
  · cases b <;> rfl
  · intro i
    fin_cases i <;> simp [boundaryRestriction,zero]

theorem actual_completion (i : Fin 3) :
    (mixedDomains i : Set Bool)=boundaryCompletion parity {0} zero i := by
  ext b
  fin_cases i
  · simp [mixedDomains,boundaryCompletion,zero]
  · exact iff_of_true (by change b∈mixedDomains (1 : Fin 3); simp [mixedDomains]) (internal_one b)
  · exact iff_of_true (by change b∈mixedDomains (2 : Fin 3); simp [mixedDomains]) (internal_two b)

theorem coordinatewise_smaller : ∀ i,mixedDomains i⊆oldDomains i := by
  intro i
  exact Finset.subset_univ _

theorem old_rank : DomainProfile.domainRank Finset.univ oldDomains=25 := by decide +kernel
theorem mixed_rank : DomainProfile.domainRank Finset.univ mixedDomains=30 := by decide +kernel

theorem rank_increases : DomainProfile.domainRank Finset.univ oldDomains <
    DomainProfile.domainRank Finset.univ mixedDomains := by rw [old_rank,mixed_rank]; decide

end ImpDichotomy.CSP.AlgebraicReductions.MixedDomainRankExample
