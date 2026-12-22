import ImpDichotomy.Complexity.MixedPrimeImageFactorization
import ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

/-! # Prime factorization of the actual original-solution coordinate image -/

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

theorem mem_realized_iff_prime_projections
    (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hsat : P.Solutions.Nonempty) (v : Space w hm raw) :
    v∈realized w hm P hclosed hne raw hraw ↔
      ∀q,∃a∈realized w hm P hclosed hne raw hraw,a q=v q := by
  letI (q : primePalette w hm) : NeZero q.val := ⟨(primePalette_primes w hm q.property).ne_zero⟩
  exact MixedPrimeImageFactorization.mem_iff_prime_projections
    (fun q : primePalette w hm => q.val) (fun q => (ActiveLinearCoordinateMachine.columns w hm q.val raw).length)
    (fun q => primePalette_primes w hm q.property) Subtype.val_injective hm
    (realized_closed w hm P hclosed hne raw hraw htables)
    ((MaintainedSourceEquationInvariant.realized_nonempty_iff w hm P hclosed hne raw hraw).mpr hsat) v

theorem mem_realized_iff_satisfiable_and_prime_projections
    (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (v : Space w hm raw) :
    v∈realized w hm P hclosed hne raw hraw ↔ P.Solutions.Nonempty ∧
      ∀q,∃a∈realized w hm P hclosed hne raw hraw,a q=v q := by
  constructor
  · intro hv
    exact ⟨(MaintainedSourceEquationInvariant.realized_nonempty_iff w hm P hclosed hne raw hraw).mp ⟨v,hv⟩,
      fun q => ⟨v,hv,rfl⟩⟩
  · rintro ⟨hsat,hproj⟩
    exact (mem_realized_iff_prime_projections w hm P hclosed hne raw hraw htables hsat v).mpr hproj

end ImpDichotomy.Complexity.LinearSolutionImage
