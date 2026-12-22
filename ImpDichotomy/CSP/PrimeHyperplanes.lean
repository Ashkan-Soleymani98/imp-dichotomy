import ImpDichotomy.CSP.PrimeGraphRelations
import Mathlib.GroupTheory.Index

/-!
# Prime-index equations from actual compatible relations

The zero section of a finite sum-compatible relation with a full first
projection and one prime cyclic last coordinate is empty, full, or an
actual affine prime equation.  In the proper nonempty case its additive
functional is surjective and its kernel has index exactly the prime.
This is the mixed-characteristic meaning of codimension one used in the
last linear step of Zhuk Theorem 5.7; no equation is supplied as a premise.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra

variable {V : Type} [AddCommGroup V] {p : ℕ} [Fact p.Prime]

def zeroSection (R : Set (V × ZMod p)) : Set V := {x | (x, 0) ∈ R}

theorem nonzero_to_prime_surjective (f : V →+ ZMod p) (hf : f ≠ 0) :
    Function.Surjective f := by
  have hrange : f.range = ⊤ := (eq_bot_or_eq_top f.range).resolve_left
    (fun h => hf (AddMonoidHom.range_eq_bot_iff.mp h))
  exact AddMonoidHom.range_eq_top.mp hrange

theorem prime_kernel_index (f : V →+ ZMod p) (hf : f ≠ 0) : f.ker.index = p := by
  rw [AddSubgroup.index_ker, f.range_eq_top_of_surjective (nonzero_to_prime_surjective f hf)]
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]

/-- A genuine prime equation, including a surjectivity and exact-index certificate. -/
theorem exists_prime_equation_of_proper_nonempty_zeroSection [Finite V]
    {k : ℕ} (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := V × ZMod p) (k := k)))
    {R : Set (V × ZMod p)}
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
  obtain ⟨f, b, hgraph⟩ := exists_affine_graph_of_sumClosed hk hid hR hproj hRproper
  have heq (x : V) : x ∈ zeroSection R ↔ f x = -b := by
    change (x, 0) ∈ R ↔ _
    rw [hgraph]
    constructor
    · intro h
      exact eq_neg_of_add_eq_zero_left h.symm
    · intro h
      rw [h, neg_add_cancel]
  have hf : f ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := hne
    have hb : b = 0 := by simpa only [hzero, AddMonoidHom.zero_apply, neg_eq_zero] using heq a |>.mp ha |>.symm
    apply hproper
    apply Set.eq_univ_of_forall
    intro x
    exact (heq x).mpr (by simp only [hzero, AddMonoidHom.zero_apply, hb, neg_zero])
  exact ⟨f, -b, hf, nonzero_to_prime_surjective f hf, prime_kernel_index f hf, heq⟩

/-- Empty and full sections are retained, including a zero-dimensional first factor. -/
theorem zeroSection_empty_full_or_prime_equation [Finite V]
    {k : ℕ} (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := V × ZMod p) (k := k)))
    {R : Set (V × ZMod p)}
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
    · exact Or.inr (Or.inr (exists_prime_equation_of_proper_nonempty_zeroSection
        hk hid hR hproj hne hfull))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end ImpDichotomy.CSP.PrimeAffine
