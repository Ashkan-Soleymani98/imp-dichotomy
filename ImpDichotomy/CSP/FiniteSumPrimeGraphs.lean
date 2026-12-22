import ImpDichotomy.CSP.FiniteSumCosets
import ImpDichotomy.CSP.PrimeHyperplanes

/-!
# Prime affine graphs for arbitrary finite source sum groups

The finite coset theorem removes global idempotence of the source group.
A full first projection and a proper compatible relation to a prime cyclic
last coordinate still yield an actual affine additive graph.  Its zero
section is empty, full, or a surjective prime-index additive equation.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra

variable {V K : Type} [AddCommGroup V] [AddCommGroup K]

theorem exists_affine_graph_of_finite_sumClosed [Finite V] [Finite K] [IsSimpleAddGroup K]
    {k : ℕ} (hk : 2 ≤ k) {R : Set (V × K)}
    (hR : IsSubuniverse (sumOperation (G := V × K) (k := k)) R)
    (hproj : FullFirstProjection R) (hproper : R ≠ Set.univ) :
    ∃ f : V →+ K, ∃ b : K, ∀ x : V, ∀ z : K, (x, z) ∈ R ↔ z = f x + b := by
  obtain ⟨b, hb⟩ := hproj 0
  obtain ⟨H, hcoset⟩ := exists_coset_at_of_sum_closed hk hR (0, b) hb
  have hHproj : FullFirstProjection (H : Set (V × K)) := by
    intro x
    obtain ⟨z, hz⟩ := hproj x
    refine ⟨z - b, ?_⟩
    simpa only [Prod.mk_sub_mk, sub_zero] using (hcoset (x, z)).mp hz
  have hHne : H ≠ ⊤ := by
    intro htop
    apply hproper
    apply Set.eq_univ_of_forall
    intro v
    apply (hcoset v).mpr
    rw [htop]
    exact AddSubgroup.mem_top _
  refine ⟨graphHom H hHproj hHne, b, ?_⟩
  intro x z
  rw [hcoset (x, z)]
  simp only [Prod.mk_sub_mk, sub_zero]
  rw [mem_subgroup_graphHom_iff]
  constructor
  · intro heq
    exact sub_eq_iff_eq_add.mp heq.symm
  · intro heq
    rw [heq, add_sub_cancel_right]

variable {p : ℕ} [Fact p.Prime]

theorem exists_prime_equation_of_finite_sumClosed_section [Finite V]
    {k : ℕ} (hk : 2 ≤ k) {R : Set (V × ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := V × ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R) (hne : (zeroSection R).Nonempty)
    (hproper : zeroSection R ≠ Set.univ) :
    ∃ f : V →+ ZMod p, ∃ b : ZMod p,
      f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
      ∀ x : V, x ∈ zeroSection R ↔ f x = b := by
  have hRproper : R ≠ Set.univ := by
    intro hfull
    apply hproper
    simp only [zeroSection, hfull, Set.mem_univ, Set.setOf_true]
  obtain ⟨f, b, hgraph⟩ := exists_affine_graph_of_finite_sumClosed hk hR hproj hRproper
  have heq (x : V) : x ∈ zeroSection R ↔ f x = -b := by
    change (x, 0) ∈ R ↔ _
    rw [hgraph]
    constructor
    · intro h; exact eq_neg_of_add_eq_zero_left h.symm
    · intro h; rw [h, neg_add_cancel]
  have hf : f ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := hne
    have hneg : (0 : ZMod p) = -b := by
      simpa only [hzero, AddMonoidHom.zero_apply] using (heq a).mp ha
    have hb : b = 0 := neg_eq_zero.mp hneg.symm
    apply hproper
    apply Set.eq_univ_of_forall
    intro x
    exact (heq x).mpr (by simp only [hzero, AddMonoidHom.zero_apply, hb, neg_zero])
  exact ⟨f, -b, hf, nonzero_to_prime_surjective f hf, prime_kernel_index f hf, heq⟩

theorem finiteSum_zeroSection_empty_full_or_prime_equation [Finite V]
    {k : ℕ} (hk : 2 ≤ k) {R : Set (V × ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := V × ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R) :
    zeroSection R = ∅ ∨ zeroSection R = Set.univ ∨
      ∃ f : V →+ ZMod p, ∃ b : ZMod p,
        f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
        ∀ x : V, x ∈ zeroSection R ↔ f x = b := by
  classical
  by_cases hne : (zeroSection R).Nonempty
  · by_cases hfull : zeroSection R = Set.univ
    · exact Or.inr (Or.inl hfull)
    · exact Or.inr (Or.inr (exists_prime_equation_of_finite_sumClosed_section hk hR hproj hne hfull))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end ImpDichotomy.CSP.PrimeAffine
