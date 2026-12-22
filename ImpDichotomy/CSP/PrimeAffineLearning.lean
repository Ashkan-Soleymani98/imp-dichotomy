import ImpDichotomy.CSP.PrimeHyperplanes
import ImpDichotomy.CSP.AffineLearning
import Mathlib.Algebra.Module.ZMod

/-!
# Learning the equation derived from a compatible prime extension

The coefficients here are derived from the actual additive graph theorem.
Consequently the coordinate-query learner applies to the zero section of
a given sum-compatible relation, without an assumed affine equation.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra AffineLearning
open scoped BigOperators

variable {p n : ℕ} [Fact p.Prime]

def additiveCoefficients (f : (Fin n → ZMod p) →+ ZMod p) : Fin n → ZMod p :=
  fun i => f (Pi.single i 1)

theorem additive_eq_linearValue (f : (Fin n → ZMod p) →+ ZMod p) (v : Fin n → ZMod p) :
    f v = linearValue (additiveCoefficients f) v := by
  classical
  have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ZMod p) : Fin n → ZMod p) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f (v i • (Pi.single i 1 : Fin n → ZMod p)) = f (Pi.single i 1) * v i
  rw [ZMod.map_smul]
  exact mul_comm _ _

/-- The finite relation itself supplies coefficients, including empty and full sections. -/
theorem exists_coefficients_of_prime_extension
    {k : ℕ} (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := (Fin n → ZMod p) × ZMod p) (k := k)))
    {R : Set ((Fin n → ZMod p) × ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := (Fin n → ZMod p) × ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R) :
    ∃ c : Fin n → ZMod p, ∃ b : ZMod p,
      ∀ v, v ∈ zeroSection R ↔ linearValue c v = b := by
  rcases zeroSection_empty_full_or_prime_equation hk hid hR hproj with hempty | hfull | hprime
  · refine ⟨0, 1, ?_⟩
    intro v
    simp only [hempty, Set.mem_empty_iff_false, linearValue, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_ne_one]
  · refine ⟨0, 0, ?_⟩
    intro v
    simp only [hfull, Set.mem_univ, linearValue, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
  · obtain ⟨f, b, _, _, _, heq⟩ := hprime
    refine ⟨additiveCoefficients f, b, ?_⟩
    intro v
    rw [heq, additive_eq_linearValue]

/-- Correctness of the actual executable learner from relation preservation alone. -/
theorem learn_prime_extension_correct
    {k : ℕ} (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := (Fin n → ZMod p) × ZMod p) (k := k)))
    {R : Set ((Fin n → ZMod p) × ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := (Fin n → ZMod p) × ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R)
    (alphabet : List (ZMod p)) (complete : ∀ a, a ∈ alphabet)
    (oracle : (Fin n → ZMod p) → Bool)
    (horacle : ∀ v, oracle v = true ↔ v ∈ zeroSection R) (v : Fin n → ZMod p) :
    (learnEquation alphabet oracle).1.Holds v ↔ v ∈ zeroSection R := by
  obtain ⟨c, b, heq⟩ := exists_coefficients_of_prime_extension hk hid hR hproj
  exact (learnEquation_correct alphabet complete oracle c b
    (fun v => (horacle v).trans (heq v)) v).trans (heq v).symm

/-- The learner makes at most `p*n+1` membership queries with a length-`p` alphabet. -/
theorem learn_prime_extension_calls_le
    (alphabet : List (ZMod p)) (complete : ∀ a, a ∈ alphabet) (hlen : alphabet.length = p)
    (oracle : (Fin n → ZMod p) → Bool) :
    (learnEquation alphabet oracle).2 ≤ p * n + 1 := by
  simpa only [hlen] using learnEquation_calls_le_sharp alphabet complete oracle

end ImpDichotomy.CSP.PrimeAffine
