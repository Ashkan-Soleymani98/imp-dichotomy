import ImpDichotomy.Algebra.TaylorCyclic
import ImpDichotomy.Algorithm.Membership

/-!
# The linear membership test for Taylor languages

The Barto--Kozik theorem supplies the prime cyclic polymorphism required by
the algebraic reconstruction argument. Thus the semantic correctness theorem
below requires only the Taylor-language hypothesis, with no cyclic-operation
input remaining.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction

variable {X D : Type} [Fintype D]

theorem hasTaylor_mem_ideal_iff_explicitSystem_test [Fintype X]
    {Γ : Language D} (hΓ : HasTaylor Γ) (d : ℕ)
    (P : Instance Γ X) (label : D → ℚ) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    f ∈ P.vanishingIdeal label ↔
      ∀ z : IndicatorSpace X D d,
        assembledSystem (explicitLocalEquationData d P.Solutions) z = 0 →
          indicatorQueryFunctional d label f hf z = 0 := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (Fintype.card D + 1)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, hidem, hcyclic⟩ :=
    Algebra.hasTaylor_exists_prime_cyclic_polymorphism Γ hΓ hp (by omega)
  exact mem_ideal_iff_explicitSystem_test d s hcyclic hidem hs P label f hf

end ImpDichotomy.Algorithm
