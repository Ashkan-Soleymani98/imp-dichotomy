import ImpDichotomy.CSP.MixedPrimeEquations

/-!
# The final mixed-prime linear step of Zhuk Theorem 5.7

From the actual compatible extension with full first projection we obtain
an explicit coefficient equation on the original product of prime cyclic
carriers.  Its proper nonempty case has an actual surjective additive
functional of prime kernel index.  The crucial-instance construction of
this extension is a separate theorem, not a premise disguised as an equation.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra

variable {p n : ℕ} [Fact p.Prime]

theorem zeroSection_empty_full_or_mixedPrime_equation
    (primes : Fin n → ℕ) (hprimes : ∀ i, (primes i).Prime)
    {k : ℕ} (hk : 2 ≤ k)
    (hid : IsIdempotent
      (sumOperation (G := (∀ i, ZMod (primes i)) × ZMod p) (k := k)))
    {R : Set ((∀ i, ZMod (primes i)) × ZMod p)}
    (hR : IsSubuniverse
      (sumOperation (G := (∀ i, ZMod (primes i)) × ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R) :
    zeroSection R = ∅ ∨ zeroSection R = Set.univ ∨
      ∃ c : Fin n → ZMod p, ∃ b : ZMod p,
        (∀ v, v ∈ zeroSection R ↔ mixedPrimeLinearValue primes c v = b) ∧
        ∃ f : (∀ i, ZMod (primes i)) →+ ZMod p,
          f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
          (∀ v, f v = mixedPrimeLinearValue primes c v) ∧
          ∃ i, primes i = p ∧ coordinateHom primes f i ≠ 0 := by
  letI (i : Fin n) : Fact (primes i).Prime := ⟨hprimes i⟩
  rcases zeroSection_empty_full_or_prime_equation hk hid hR hproj with hempty | hfull | heq
  · exact Or.inl hempty
  · exact Or.inr (Or.inl hfull)
  · obtain ⟨f, b, hf, hsurj, hindex, heq⟩ := heq
    let c : Fin n → ZMod p := fun i => coordinateHom primes f i 1
    have hvalue (v : ∀ i, ZMod (primes i)) : f v = mixedPrimeLinearValue primes c v :=
      additive_eq_mixedPrimeLinearValue primes hprimes f v
    refine Or.inr (Or.inr ⟨c, b, ?_, f, hf, hsurj, hindex, hvalue,
      exists_matching_prime_of_nonzero primes hprimes f hf⟩)
    intro v
    rw [heq, hvalue]

end ImpDichotomy.CSP.PrimeAffine
