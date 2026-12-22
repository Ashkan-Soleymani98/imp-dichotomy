import ImpDichotomy.Algorithm.OrderedMonomialIndices
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # The initial ideal and exact degree-bounded leading monomials

This proves the second equality of paper Equation (7.1) using the genuine
monomial ideal, not an assumed description of its exponent set. Multiplying
by a monomial realizes every bounded initial exponent at the same degree.
-/

namespace ImpDichotomy.Algorithm.Groebner

open LinearAlgebra OrderedPolynomialCoordinates
open scoped MonomialOrder

variable {n d M : ℕ}

def initialExponent (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ)) (α : Fin n →₀ ℕ) : Prop :=
  ∃ f ∈ I, f ≠ 0 ∧ m.degree f ≤ α

noncomputable def initialIdeal (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ)) :
    Ideal (MvPolynomial (Fin n) ℚ) :=
  Ideal.span ((fun α => MvPolynomial.monomial α (1 : ℚ)) '' {α | ∃ f ∈ I, f ≠ 0 ∧ m.degree f = α})

theorem mem_initialIdeal_iff (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (g : MvPolynomial (Fin n) ℚ) :
    g ∈ initialIdeal m I ↔ ∀ α ∈ g.support, initialExponent m I α := by
  rw [initialIdeal, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h α hα
    obtain ⟨β,⟨f,hf,hne,rfl⟩,hle⟩ := h α hα
    exact ⟨f,hf,hne,hle⟩
  · intro h α hα
    obtain ⟨f,hf,hne,hle⟩ := h α hα
    exact ⟨m.degree f,⟨f,hf,hne,rfl⟩,hle⟩

theorem monomial_mem_initialIdeal_iff (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ)) (α : Fin n →₀ ℕ) :
    MvPolynomial.monomial α (1 : ℚ) ∈ initialIdeal m I ↔ initialExponent m I α := by
  rw [mem_initialIdeal_iff]
  simp

theorem initialExponent_mono (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    {α β : Fin n →₀ ℕ} (h : initialExponent m I α) (hle : α ≤ β) : initialExponent m I β := by
  obtain ⟨f,hf,hne,hα⟩ := h
  exact ⟨f,hf,hne,hα.trans hle⟩

theorem truncated_leading_iff_initial (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (α : BoundedMonomial (Fin n) d) :
    (∃ f ∈ I, f ≠ 0 ∧ f.totalDegree ≤ d ∧ m.degree f = α.val) ↔
      MvPolynomial.monomial α.val (1 : ℚ) ∈ initialIdeal m I := by
  rw [monomial_mem_initialIdeal_iff]
  constructor
  · rintro ⟨f,hf,hne,_,heq⟩
    exact ⟨f,hf,hne,heq.le⟩
  · rintro ⟨f,hf,hne,hdiv⟩
    let multiple := MvPolynomial.monomial (α.val-m.degree f) (1 : ℚ) * f
    have hm : (MvPolynomial.monomial (α.val-m.degree f) (1 : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0 := by simp
    have hmultiple : multiple ≠ 0 := mul_ne_zero hm hne
    have hlead : m.degree multiple = α.val := by
      dsimp only [multiple]
      rw [m.degree_mul hm hne]
      simp only [m.degree_monomial, one_ne_zero, if_false]
      exact tsub_add_cancel_of_le hdiv
    refine ⟨multiple, I.mul_mem_left _ hf, hmultiple, ?_, hlead⟩
    rw [← hdegree multiple, hlead]
    exact α.property

def truncatedIdealSpace (I : Ideal (MvPolynomial (Fin n) ℚ)) (d : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) where
  carrier := {f | f ∈ I ∧ f.totalDegree ≤ d}
  zero_mem' := ⟨I.zero_mem, by simp⟩
  add_mem' hf hg := ⟨I.add_mem hf.1 hg.1, (MvPolynomial.totalDegree_add _ _).trans (max_le hf.2 hg.2)⟩
  smul_mem' a f hf := ⟨by rw [MvPolynomial.smul_eq_C_mul]; exact I.mul_mem_left _ hf.1,
    (MvPolynomial.totalDegree_smul_le a f).trans hf.2⟩

theorem pivots_iff_initial (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Echelon bs)
    (hspan : (pivotSpan bs).map (polynomialMap e) = truncatedIdealSpace I d)
    (α : BoundedMonomial (Fin n) d) :
    (∃ b ∈ bs, (e b.pivot).val = α.val) ↔ MvPolynomial.monomial α.val (1 : ℚ) ∈ initialIdeal m I := by
  rw [leading_monomials_of_span m e horder bs hbs, hspan]
  apply Iff.trans ?_ (truncated_leading_iff_initial m hdegree I α)
  constructor
  · rintro ⟨f,⟨hf,hdeg⟩,hne,hlead⟩
    exact ⟨f,hf,hne,hdeg,hlead⟩
  · rintro ⟨f,hf,hne,hdeg,hlead⟩
    exact ⟨f,⟨hf,hdeg⟩,hne,hlead⟩

theorem grlex_pivots_iff_initial (I : Ideal (MvPolynomial (Fin n) ℚ))
    (bs : List (PivotRow (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).length))
    (hbs : Echelon bs)
    (hspan : (pivotSpan bs).map (polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d)) = truncatedIdealSpace I d)
    (α : BoundedMonomial (Fin n) d) :
    (∃ b ∈ bs, (orderedMonomialEquiv MonomialOrder.degLex d b.pivot).val = α.val) ↔
      MvPolynomial.monomial α.val (1 : ℚ) ∈ initialIdeal MonomialOrder.degLex I :=
  pivots_iff_initial _ (fun _ => MvPolynomial.degree_degLexDegree) _
    (orderedMonomialEquiv_strictAnti _ _) I bs hbs hspan α

end ImpDichotomy.Algorithm.Groebner
