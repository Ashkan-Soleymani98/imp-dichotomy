import ImpDichotomy.Separation

/-!
# Integer congruences force rational spanning

This is the integral-linear-algebra part of Lemma 3.2. A self-map preserving a
rational subspace and congruent to the identity modulo an integer `m ≥ 2` on
integer points has image spanning that subspace. The proof uses a separating
functional and a minimum positive integer value, rather than a lattice basis.

The cyclic-operation congruence itself is a separate combinatorial statement.
-/

namespace ImpDichotomy.Reconstruction

open scoped BigOperators

/-- Include integer-coordinate vectors in rational-coordinate space. -/
def intVector {I : Type} (z : I → ℤ) : I → ℚ := fun i => z i

/-- A common nonzero integer multiple clears all coordinates of a rational
vector in a finite coordinate space. -/
theorem exists_integer_multiple_vector {I : Type} [Fintype I] (v : I → ℚ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ z : I → ℤ, intVector z = (c : ℚ) • v := by
  classical
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) v
  have hcoord : ∀ i, ∃ z : ℤ, (z : ℚ) = (c : ℤ) • v i := by
    intro i
    exact hc i
  choose z hz using hcoord
  refine ⟨c, nonZeroDivisors.coe_ne_zero c, z, ?_⟩
  ext i
  simpa [intVector, Algebra.smul_def] using hz i

/-- Clearing the finitely many standard-basis values of a rational linear
functional makes it integer-valued on all integer-coordinate vectors. -/
theorem exists_integer_multiple_functional {I : Type} [Fintype I]
    (ℓ : (I → ℚ) →ₗ[ℚ] ℚ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ g : (I → ℤ) → ℤ,
      ∀ z, (g z : ℚ) = (c : ℚ) * ℓ (intVector z) := by
  classical
  obtain ⟨c, hc, a, ha⟩ :=
    exists_integer_multiple_vector (fun i => ℓ (Pi.single i 1))
  refine ⟨c, hc, fun z => ∑ i, a i * z i, ?_⟩
  intro z
  calc
    ((∑ i, a i * z i : ℤ) : ℚ) = ∑ i, (a i : ℚ) * (z i : ℚ) := by
      push_cast
      rfl
    _ = ∑ i, (c : ℚ) * ℓ (Pi.single i 1) * (z i : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hai := congrFun ha i
      change (a i : ℚ) = (c : ℚ) * ℓ (Pi.single i 1) at hai
      rw [hai]
    _ = (c : ℚ) * ℓ (intVector z) := by
      rw [linearFunctional_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [intVector]
      ring

/-- The image of a subspace-preserving map spans the subspace if the map is
congruent to the identity modulo `m ≥ 2` on its integer points.

No regularity, homogeneity, or multilinearity of the map is needed here.
Only its preservation of the subspace and the stated integer congruence are
assumed. In the paper the map is the diagonal of a multilinear extension.
-/
theorem span_image_eq_of_integer_congruence {I : Type} [Fintype I]
    (H : Submodule ℚ (I → ℚ)) (Φ : (I → ℚ) → (I → ℚ))
    (hclosed : ∀ v ∈ H, Φ v ∈ H) (m : ℕ) (hm : 2 ≤ m)
    (hcong : ∀ z : I → ℤ, intVector z ∈ H →
      ∃ w : I → ℤ, Φ (intVector z) - intVector z = (m : ℚ) • intVector w) :
    Submodule.span ℚ (Φ '' (H : Set (I → ℚ))) = H := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hclosed v hv
  · intro v hv
    by_contra hvspan
    let K := Submodule.span ℚ (Φ '' (H : Set (I → ℚ)))
    obtain ⟨ℓ, hzero, hvone⟩ :=
      LinearMap.exists_extend_of_notMem (0 : K →ₗ[ℚ] ℚ) hvspan 1
    have hkill : ∀ z : I → ℤ, intVector z ∈ H → ℓ (Φ (intVector z)) = 0 := by
      intro z hz
      have hmem : Φ (intVector z) ∈ K :=
        Submodule.subset_span ⟨intVector z, hz, rfl⟩
      have hh := congrArg (fun f : K →ₗ[ℚ] ℚ => f ⟨Φ (intVector z), hmem⟩) hzero
      simpa using hh
    obtain ⟨c, hc, g, hg⟩ := exists_integer_multiple_functional ℓ
    obtain ⟨a, ha, z₀, hz₀⟩ := exists_integer_multiple_vector v
    have hz₀mem : intVector z₀ ∈ H := by
      rw [hz₀]
      exact H.smul_mem (a : ℚ) hv
    have hz₀nonzero : g z₀ ≠ 0 := by
      intro hgz
      have hh := hg z₀
      rw [hgz, hz₀, map_smul, hvone] at hh
      have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
      have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
      have hprod : (c : ℚ) * (a : ℚ) = 0 := by
        simpa only [smul_eq_mul, mul_one, Int.cast_zero] using hh.symm
      exact (mul_ne_zero hcq haq) hprod
    have hex : ∃ n : ℕ, ∃ z : I → ℤ,
        intVector z ∈ H ∧ g z ≠ 0 ∧ (g z).natAbs = n :=
      ⟨(g z₀).natAbs, z₀, hz₀mem, hz₀nonzero, rfl⟩
    obtain ⟨z, hzmem, hznonzero, hzn⟩ := Nat.find_spec hex
    obtain ⟨w, hw⟩ := hcong z hzmem
    have hmq : (m : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : m ≠ 0)
    have hwmem : intVector w ∈ H := by
      have hh := H.sub_mem (hclosed _ hzmem) hzmem
      rw [hw] at hh
      exact (H.smul_mem_iff hmq).mp hh
    have hq : -(g z : ℚ) = (m : ℚ) * (g w : ℚ) := by
      have hl := congrArg ℓ hw
      rw [map_sub, map_smul, hkill z hzmem, zero_sub] at hl
      calc
        -(g z : ℚ) = (c : ℚ) * -ℓ (intVector z) := by rw [hg]; ring
        _ = (c : ℚ) * ((m : ℚ) * ℓ (intVector w)) := by
          simpa only [smul_eq_mul] using congrArg (fun q : ℚ => (c : ℚ) * q) hl
        _ = (m : ℚ) * (g w : ℚ) := by rw [hg]; ring
    have hzw : -g z = (m : ℤ) * g w := by exact_mod_cast hq
    have hwnonzero : g w ≠ 0 := by
      intro hwzero
      rw [hwzero, mul_zero] at hzw
      exact hznonzero (neg_eq_zero.mp hzw)
    have habs : (g z).natAbs = m * (g w).natAbs := by
      simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using
        congrArg Int.natAbs hzw
    have hmin : Nat.find hex ≤ (g w).natAbs :=
      Nat.find_min' hex ⟨w, hwmem, hwnonzero, rfl⟩
    have hwpos : 0 < (g w).natAbs := Int.natAbs_pos.mpr hwnonzero
    have hmul := Nat.mul_le_mul_right (g w).natAbs hm
    omega

end ImpDichotomy.Reconstruction
