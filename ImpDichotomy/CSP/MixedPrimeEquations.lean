import ImpDichotomy.CSP.PrimeHyperplanes

/-!
# Additive equations on products of prime cyclic groups

An actual functional to `ZMod p` splits as the sum of its coordinate
homomorphisms.  Every coordinate of a different prime characteristic
vanishes.  Thus the prime-index equation obtained from a compatible
extension depends only on the factors of its own characteristic.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open scoped BigOperators

variable {p q n : ℕ} [Fact p.Prime]

theorem prime_hom_eq_zero_of_ne [Fact q.Prime] (g : ZMod q →+ ZMod p) (hne : q ≠ p) :
    g = 0 := by
  by_contra hg
  have hdvd : p ∣ q := by
    simpa only [Nat.card_zmod] using
      AddSubgroup.card_dvd_of_surjective g (nonzero_to_prime_surjective g hg)
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp hdvd).symm

def coordinateHom (primes : Fin n → ℕ)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (i : Fin n) : ZMod (primes i) →+ ZMod p :=
  f.comp (AddMonoidHom.single (fun j => ZMod (primes j)) i)

@[simp]
theorem coordinateHom_apply (primes : Fin n → ℕ)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (i : Fin n) (a : ZMod (primes i)) :
    coordinateHom primes f i a = f (Pi.single i a) := rfl

theorem additive_eq_sum_coordinateHom (primes : Fin n → ℕ)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (v : ∀ i, ZMod (primes i)) :
    f v = ∑ i, coordinateHom primes f i (v i) := by
  have hv : v = ∑ i : Fin n, Pi.single i (v i) := by
    funext j
    simp
  conv_lhs => rw [hv]
  exact map_sum f _ _

theorem coordinateHom_zero_of_ne_prime (primes : Fin n → ℕ)
    (hprimes : ∀ i, (primes i).Prime)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (i : Fin n) (hne : primes i ≠ p) :
    coordinateHom primes f i = 0 := by
  letI : Fact (primes i).Prime := ⟨hprimes i⟩
  exact prime_hom_eq_zero_of_ne _ hne

/-- Mixed characteristics outside the equation's prime contribute zero. -/
theorem additive_eq_sum_matching_prime (primes : Fin n → ℕ)
    (hprimes : ∀ i, (primes i).Prime)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (v : ∀ i, ZMod (primes i)) :
    f v = ∑ i ∈ Finset.univ.filter (fun i => primes i = p), coordinateHom primes f i (v i) := by
  rw [additive_eq_sum_coordinateHom primes f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hnot
  have hne : primes i ≠ p := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnot
  rw [coordinateHom_zero_of_ne_prime primes hprimes f i hne, AddMonoidHom.zero_apply]

/-- Transport between equal prime cyclic carriers, with no choice of numbering. -/
def primeCastHom {q p : ℕ} (h : q = p) : ZMod q →+ ZMod p := by
  subst q
  exact AddMonoidHom.id _

omit [Fact p.Prime] in
@[simp]
theorem primeCastHom_rfl (a : ZMod p) : primeCastHom rfl a = a := rfl

theorem prime_hom_apply (g : ZMod p →+ ZMod p) (a : ZMod p) : g a = g 1 * a := by
  have h := ZMod.map_smul g a (1 : ZMod p)
  simpa only [smul_eq_mul, mul_one, mul_comm] using h

/-- An explicit coefficient expression on a product of possibly different primes. -/
def mixedPrimeLinearValue (primes : Fin n → ℕ) (c : Fin n → ZMod p)
    (v : ∀ i, ZMod (primes i)) : ZMod p :=
  ∑ i, if h : primes i = p then c i * primeCastHom h (v i) else 0

theorem additive_eq_mixedPrimeLinearValue (primes : Fin n → ℕ)
    (hprimes : ∀ i, (primes i).Prime)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (v : ∀ i, ZMod (primes i)) :
    f v = mixedPrimeLinearValue primes (fun i => coordinateHom primes f i 1) v := by
  rw [additive_eq_sum_coordinateHom primes f]
  unfold mixedPrimeLinearValue
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : primes i = p
  · rw [dif_pos h]
    have hgeneral {q : ℕ} (heq : q = p) (g : ZMod q →+ ZMod p) (a : ZMod q) :
        g a = g 1 * primeCastHom heq a := by
      subst q
      exact prime_hom_apply g a
    exact hgeneral h (coordinateHom primes f i) (v i)
  · rw [dif_neg h, coordinateHom_zero_of_ne_prime primes hprimes f i h,
      AddMonoidHom.zero_apply]

/-- A nonzero functional forces at least one factor of the same prime. -/
theorem exists_matching_prime_of_nonzero (primes : Fin n → ℕ)
    (hprimes : ∀ i, (primes i).Prime)
    (f : (∀ i, ZMod (primes i)) →+ ZMod p) (hf : f ≠ 0) :
    ∃ i, primes i = p ∧ coordinateHom primes f i ≠ 0 := by
  classical
  by_contra h
  apply hf
  apply AddMonoidHom.ext
  intro v
  rw [additive_eq_sum_coordinateHom primes f]
  change (∑ i, coordinateHom primes f i (v i)) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : primes i = p
  · have hz : coordinateHom primes f i = 0 := by
      by_contra hn
      exact h ⟨i, hi, hn⟩
    rw [hz, AddMonoidHom.zero_apply]
  · rw [coordinateHom_zero_of_ne_prime primes hprimes f i hi, AddMonoidHom.zero_apply]

end ImpDichotomy.CSP.PrimeAffine
