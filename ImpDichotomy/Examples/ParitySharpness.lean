import ImpDichotomy.Algebra.MaltsevGeneration
import ImpDichotomy.Reconstruction.PolynomialCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Proposition 3.6: the 2d reconstruction bound is sharp

The full Boolean cube and its even-parity relation have identical proper
projections and are preserved by the same XOR Mal'tsev operation. An
explicit difference of two d-fold sign products separates their numerical
degree-d evaluation spaces.
-/

namespace ImpDichotomy.Examples.ParitySharpness

open Algebra Reconstruction
open scoped Classical BigOperators

abbrev Variables (d : ℕ) := Fin d⊕Fin d
def label (b : Bool) : ℚ := if b then 1 else 0
def character (b : Bool) : ℚ := if b then -1 else 1
def maltsev (a : Fin 3→Bool) : Bool := xor (xor (a 0) (a 1)) (a 2)
def evenParity (d : ℕ) : Set (Variables d→Bool) := {φ | ∏x,character (φ x)=1}

theorem character_eq (b : Bool) : character b=1-2*label b := by cases b <;> norm_num [character,label]

theorem maltsev_identities : IsMaltsev maltsev := by
  constructor <;> intro a b <;> cases a <;> cases b <;> decide

theorem character_maltsev (a : Fin 3→Bool) :
    character (maltsev a)=character (a 0)*character (a 1)*character (a 2) := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> norm_num [maltsev,character,h0,h1,h2]

theorem character_product_cases {X : Type} (S : Finset X) (φ : X→Bool) :
    (∏x∈S,character (φ x))=1 ∨ (∏x∈S,character (φ x))=-1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx]
    rcases ih with h | h <;> cases hφ : φ x <;> rw [h] <;> norm_num [character,hφ]

theorem character_product_square {X : Type} (S : Finset X) (φ : X→Bool) :
    (∏x∈S,character (φ x))*(∏x∈S,character (φ x))=1 := by
  rcases character_product_cases S φ with h | h <;> rw [h] <;> norm_num

theorem evenParity_closed (d : ℕ) : IsSubuniverse (coordinatewise maltsev) (evenParity d) := by
  intro rows hrows
  change (∏x,character (maltsev (fun i=>rows i x)))=1
  simp_rw [character_maltsev]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have h0 : (∏x,character (rows 0 x))=1 := hrows 0
  have h1 : (∏x,character (rows 1 x))=1 := hrows 1
  have h2 : (∏x,character (rows 2 x))=1 := hrows 2
  rw [h0,h1,h2]
  norm_num

theorem cube_closed (d : ℕ) : IsSubuniverse (coordinatewise maltsev) (Set.univ : Set (Variables d→Bool)) := by
  intro _ _
  trivial

theorem variables_card (d : ℕ) : Fintype.card (Variables d)=2*d := by simp [Variables]; omega

theorem projection_repair (d : ℕ) (U : Finset (Variables d)) (hU : U.card<2*d) (φ : Variables d→Bool) :
    ∃ψ∈evenParity d,∀x∈U,ψ x=φ x := by
  classical
  obtain ⟨x,hx⟩ : ∃x : Variables d,x∉U := by
    by_contra h
    push_neg at h
    have he : U=Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [he,Finset.card_univ,variables_card] at hU
    omega
  have build (b : Bool) (hb : character b*(∏y∈(Finset.univ : Finset (Variables d))\{x},character (φ y))=1) :
      ∃ψ∈evenParity d,∀y∈U,ψ y=φ y := by
    let ψ := Function.update φ x b
    have hc : (fun y=>character (ψ y))=Function.update (fun y=>character (φ y)) x (character b) := by
      funext y
      by_cases hy : y=x
      · subst y; simp [ψ]
      · simp [ψ,hy]
    refine ⟨ψ,?_,?_⟩
    · change (∏y,character (ψ y))=1
      rw [hc,Finset.prod_update_of_mem (Finset.mem_univ x)]
      exact hb
    · intro y hy
      have hyx : y≠x := by intro he; subst y; exact hx hy
      simp [ψ,hyx]
  rcases character_product_cases ((Finset.univ : Finset (Variables d))\{x}) φ with h | h
  · apply build false
    rw [h]
    norm_num [character]
  · apply build true
    rw [h]
    norm_num [character]

theorem projections_agree (d : ℕ) (hd : 1 ≤ d) (U : Finset (Variables d)) (hU : U.card≤2*d-1) :
    relationProjection U (Set.univ : Set (Variables d→Bool))=relationProjection U (evenParity d) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨φ,_,rfl⟩
    obtain ⟨ψ,hψ,hagree⟩ := projection_repair d U (by omega) φ
    exact ⟨ψ,hψ,funext (fun x=>hagree x.val x.property)⟩
  · exact Set.image_mono (Set.subset_univ _)

noncomputable def witness (d : ℕ) : MvPolynomial (Variables d) ℚ :=
  (∏i : Fin d,(1-MvPolynomial.C 2*MvPolynomial.X (Sum.inl i)))-
    (∏i : Fin d,(1-MvPolynomial.C 2*MvPolynomial.X (Sum.inr i)))

theorem witness_degree (d : ℕ) : (witness d).totalDegree≤d := by
  have hf (x : Variables d) : (1-MvPolynomial.C (2 : ℚ)*MvPolynomial.X x).totalDegree≤1 := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hp (f : Fin d→Variables d) :
      (∏i : Fin d,(1-MvPolynomial.C (2 : ℚ)*MvPolynomial.X (f i))).totalDegree≤d := by
    apply (MvPolynomial.totalDegree_finset_prod Finset.univ _).trans
    calc
      _ ≤ ∑_i : Fin d,(1 : ℕ) := Finset.sum_le_sum (fun i _=>hf (f i))
      _ = d := by simp
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hp Sum.inl) (hp Sum.inr))

theorem witness_eval (d : ℕ) (φ : Variables d→Bool) :
    MvPolynomial.eval (label ∘ φ) (witness d)=
      (∏i : Fin d,character (φ (Sum.inl i)))-(∏i : Fin d,character (φ (Sum.inr i))) := by
  simp [witness,character_eq,Function.comp_def]

theorem witness_even_zero (d : ℕ) (φ : Variables d→Bool) (hφ : φ∈evenParity d) :
    MvPolynomial.eval (label ∘ φ) (witness d)=0 := by
  have hprod : (∏i : Fin d,character (φ (Sum.inl i)))*(∏i : Fin d,character (φ (Sum.inr i)))=1 := by
    simpa only [evenParity,Set.mem_setOf_eq,Fintype.prod_sum_type] using hφ
  have hsq := character_product_square (Finset.univ : Finset (Fin d)) (fun i=>φ (Sum.inr i))
  rw [witness_eval]
  linear_combination (∏i : Fin d,character (φ (Sum.inr i)))*hprod-
    (∏i : Fin d,character (φ (Sum.inl i)))*hsq

def extra (d : ℕ) (hd : 1 ≤ d) : Variables d→Bool :=
  fun x=>decide (x=Sum.inl (⟨0,by omega⟩ : Fin d))

theorem witness_extra (d : ℕ) (hd : 1 ≤ d) :
    MvPolynomial.eval (label ∘ extra d hd) (witness d)=-2 := by
  rw [witness_eval]
  let i0 : Fin d := ⟨0,by omega⟩
  have hl : (∏i : Fin d,character (extra d hd (Sum.inl i)))=-1 := by
    rw [Finset.prod_eq_single i0]
    · simp [extra,character,i0]
    · intro i _ hi
      simp [extra,character,hi,i0]
    · simp
  have hr : (∏i : Fin d,character (extra d hd (Sum.inr i)))=1 := by simp [extra,character]
  rw [hl,hr]
  norm_num

theorem extra_not_mem_even_span (d : ℕ) (hd : 1 ≤ d) :
    evaluationVector d label (extra d hd)∉numericalSpan d label (evenParity d) := by
  intro hmem
  have hker := numericalSpan_le_polynomial_ker d (witness d) (witness_degree d) label
    (evenParity d) (witness_even_zero d)
  have hz := hker hmem
  change polynomialFunctional d (witness d) (witness_degree d) (evaluationVector d label (extra d hd))=0 at hz
  rw [polynomialFunctional_evaluation,witness_extra] at hz
  norm_num at hz

theorem numerical_spans_differ (d : ℕ) (hd : 1 ≤ d) :
    numericalSpan d label (Set.univ : Set (Variables d→Bool))≠numericalSpan d label (evenParity d) := by
  intro he
  apply extra_not_mem_even_span d hd
  rw [←he]
  exact Submodule.subset_span ⟨extra d hd,Set.mem_univ _,rfl⟩

theorem proposition_3_6 (d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Variables d)=2*d ∧ IsMaltsev maltsev ∧
      IsSubuniverse (coordinatewise maltsev) (Set.univ : Set (Variables d→Bool)) ∧
      IsSubuniverse (coordinatewise maltsev) (evenParity d) ∧
      (∀U : Finset (Variables d),U.card≤2*d-1 →
        relationProjection U (Set.univ : Set (Variables d→Bool))=relationProjection U (evenParity d)) ∧
      numericalSpan d label (Set.univ : Set (Variables d→Bool))≠numericalSpan d label (evenParity d) :=
  ⟨variables_card d,maltsev_identities,cube_closed d,evenParity_closed d,
    projections_agree d hd,numerical_spans_differ d hd⟩

end ImpDichotomy.Examples.ParitySharpness
