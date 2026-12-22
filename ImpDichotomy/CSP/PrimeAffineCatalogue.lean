import ImpDichotomy.CSP.SquarefreeSeparation
import ImpDichotomy.CSP.MixedPrimeEquations

/-!
# A finite, exact catalogue of equations for a compatible prime-product table

The catalogue contains precisely the mixed-prime equations valid on the
table. A failed tuple is separated using the actual finite additive
quotient, so no affine-table characterization is an assumption. `none`
is the false equation; this also handles empty tables and zero coordinates.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra
open scoped BigOperators

variable {n k : ℕ} (primes : Fin n → ℕ)

abbrev MixedEquation := Option (Σ i : Fin n, (Fin n → ZMod (primes i)) × ZMod (primes i))

def MixedEquation.Holds (e : MixedEquation primes) (v : ∀ i, ZMod (primes i)) : Prop :=
  match e with
  | none => False
  | some ⟨i, c, b⟩ => mixedPrimeLinearValue primes c v = b

theorem primeProduct_squarefree_annihilator (hprimes : ∀ i, (primes i).Prime) :
    ∃ N : ℕ, Squarefree N ∧ ∀ v : (∀ i, ZMod (primes i)), N • v = 0 := by
  classical
  let s := Finset.univ.image primes
  let N := ∏ p ∈ s, p
  refine ⟨N, squarefree_prime_finset_product s ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprimes i
  · intro v
    funext i
    have hdvd : primes i ∣ N :=
      Finset.dvd_prod_of_mem id (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hz : (N : ZMod (primes i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    change N • v i = 0
    rw [nsmul_eq_mul, hz, zero_mul]

theorem exists_mixed_equation_separating (hprimes : ∀ i, (primes i).Prime)
    (hk : 2 ≤ k) (hid : IsIdempotent (sumOperation (G := ∀ i, ZMod (primes i)) (k := k)))
    {R : Set (∀ i, ZMod (primes i))}
    (hR : IsSubuniverse (sumOperation (G := ∀ i, ZMod (primes i)) (k := k)) R)
    {v : ∀ i, ZMod (primes i)} (hv : v ∉ R) :
    ∃ e : MixedEquation primes, (∀ a ∈ R, e.Holds primes a) ∧ ¬ e.Holds primes v := by
  classical
  letI (i : Fin n) : NeZero (primes i) := ⟨(hprimes i).ne_zero⟩
  by_cases hne : R.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let H := translatedSubgroup hk hid hR a ha
    have hvH : v - a ∉ H := by
      intro h
      exact hv ((mem_iff_sub_mem_translatedSubgroup hk hid hR a ha v).mpr h)
    obtain ⟨N, hN, hkill⟩ := primeProduct_squarefree_annihilator primes hprimes
    obtain ⟨p, hp, f, hfH, hfv⟩ := exists_prime_character_separating N hN hkill H hvH
    letI : Fact p.Prime := ⟨hp⟩
    have hf : f ≠ 0 := by
      intro hz
      exact hfv (by rw [hz, AddMonoidHom.zero_apply])
    obtain ⟨i, hi, _⟩ := exists_matching_prime_of_nonzero primes hprimes f hf
    subst p
    let c : Fin n → ZMod (primes i) := fun j => coordinateHom primes f j 1
    refine ⟨some ⟨i, c, f a⟩, ?_, ?_⟩
    · intro b hb
      change mixedPrimeLinearValue primes c b = f a
      rw [←additive_eq_mixedPrimeLinearValue primes hprimes f]
      have hz := hfH (b - a) ((mem_iff_sub_mem_translatedSubgroup hk hid hR a ha b).mp hb)
      rw [map_sub, sub_eq_zero] at hz
      exact hz
    · change ¬mixedPrimeLinearValue primes c v = f a
      rw [←additive_eq_mixedPrimeLinearValue primes hprimes f]
      intro heq
      apply hfv
      rw [map_sub, heq, sub_self]
  · refine ⟨none, ?_, id⟩
    intro a ha
    exact (hne ⟨a, ha⟩).elim

/-- Only a fixed finite table is inspected when producing this catalogue. -/
noncomputable def equationCatalogue (hprimes : ∀ i, (primes i).Prime)
    (R : Set (∀ i, ZMod (primes i))) : Finset (MixedEquation primes) := by
  classical
  letI (i : Fin n) : NeZero (primes i) := ⟨(hprimes i).ne_zero⟩
  exact Finset.univ.filter (fun e => ∀ a ∈ R, e.Holds primes a)

@[simp]
theorem mem_equationCatalogue (hprimes : ∀ i, (primes i).Prime)
    (R : Set (∀ i, ZMod (primes i))) (e : MixedEquation primes) :
    e ∈ equationCatalogue primes hprimes R ↔ ∀ a ∈ R, e.Holds primes a := by
  classical
  simp only [equationCatalogue, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_iff_equationCatalogue (hprimes : ∀ i, (primes i).Prime)
    (hk : 2 ≤ k) (hid : IsIdempotent (sumOperation (G := ∀ i, ZMod (primes i)) (k := k)))
    {R : Set (∀ i, ZMod (primes i))}
    (hR : IsSubuniverse (sumOperation (G := ∀ i, ZMod (primes i)) (k := k)) R)
    (v : ∀ i, ZMod (primes i)) :
    v ∈ R ↔ ∀ e ∈ equationCatalogue primes hprimes R, e.Holds primes v := by
  constructor
  · intro hv e he
    exact (mem_equationCatalogue primes hprimes R e).mp he v hv
  · intro hall
    by_contra hv
    obtain ⟨e, he, hfail⟩ := exists_mixed_equation_separating primes hprimes hk hid hR hv
    exact hfail (hall e ((mem_equationCatalogue primes hprimes R e).mpr he))

@[simp]
theorem false_mem_equationCatalogue_iff (hprimes : ∀ i, (primes i).Prime)
    (R : Set (∀ i, ZMod (primes i))) :
    none ∈ equationCatalogue primes hprimes R ↔ R = ∅ := by
  rw [mem_equationCatalogue]
  change (∀ a ∈ R, False) ↔ R = ∅
  simp only [Set.eq_empty_iff_forall_notMem, not_imp_not]

end ImpDichotomy.CSP.PrimeAffine
