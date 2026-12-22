import ImpDichotomy.Algebra.CyclicTaylor

/-!
# Finite preprocessing for Taylor polymorphisms

Choose a prime larger than the carrier, enumerate all operation tables of
that fixed arity, and check preservation, idempotence and cyclicity. The
Barto--Kozik theorem and the cyclic-to-Taylor converse prove exactness. No
polynomial bound on this finite preprocessing is asserted.
-/

namespace ImpDichotomy.Preprocessing

open Algebra Reconstruction

variable {D : Type}

def searchPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

theorem searchPrime_prime (n : ℕ) : (searchPrime n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).2

theorem lt_searchPrime (n : ℕ) : n < searchPrime n :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).1

def cyclicWitnessDecidable [Fintype D] [DecidableEq D] (Γ : Language D) (p : ℕ) :
    Decidable (∃ s : (Fin p → D) → D, Preserves Γ s ∧ IsIdempotent s ∧ IsFinCyclic s) := by
  unfold Preserves IsIdempotent IsFinCyclic
  infer_instance

def primeCyclicCheck [Fintype D] [DecidableEq D] (Γ : Language D) (p : ℕ) : Bool := by
  letI := cyclicWitnessDecidable Γ p
  exact decide (∃ s : (Fin p → D) → D, Preserves Γ s ∧ IsIdempotent s ∧ IsFinCyclic s)

theorem primeCyclicCheck_eq_true [Fintype D] [DecidableEq D] (Γ : Language D) (p : ℕ) :
    primeCyclicCheck Γ p = true ↔
      ∃ s : (Fin p → D) → D, Preserves Γ s ∧ IsIdempotent s ∧ IsFinCyclic s := by
  simp only [primeCyclicCheck, decide_eq_true_eq]

def hasTaylorCheck [Fintype D] [DecidableEq D] (Γ : Language D) : Bool :=
  primeCyclicCheck Γ (searchPrime (Fintype.card D))

theorem hasTaylorCheck_eq_true [Fintype D] [DecidableEq D] (Γ : Language D) :
    hasTaylorCheck Γ = true ↔ HasTaylor Γ := by
  rw [hasTaylorCheck, primeCyclicCheck_eq_true]
  exact (hasTaylor_iff_prime_cyclic_polymorphism Γ (searchPrime_prime _) (lt_searchPrime _)).symm

def hasTaylorDecider [Fintype D] [DecidableEq D] (Γ : Language D) : Decidable (HasTaylor Γ) :=
  decidable_of_iff (hasTaylorCheck Γ = true) (hasTaylorCheck_eq_true Γ)

end ImpDichotomy.Preprocessing
