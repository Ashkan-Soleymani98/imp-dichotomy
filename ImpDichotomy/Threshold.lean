import ImpDichotomy.SpanIdentity
import ImpDichotomy.Algebra.TaylorTransport
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Degree monotonicity and the Vandermonde obstruction

These are the algebraic ingredients of Section 6.1. Complexity-class conclusions
will require the completed main dichotomy.
-/

namespace ImpDichotomy

attribute [local instance] Classical.propDecidable

variable {D X : Type}

def monomialTruncation {d e : ℕ} (h : d ≤ e) :
    (BoundedMonomial X e → ℚ) →ₗ[ℚ] (BoundedMonomial X d → ℚ) where
  toFun v α := v ⟨α.val, α.property.trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem monomialTruncation_evaluationVector {d e : ℕ} (h : d ≤ e)
    (label : D → ℚ) (φ : X → D) :
    monomialTruncation h (evaluationVector e label φ) = evaluationVector d label φ := rfl

theorem spanCondition_mono [Fintype D] (Γ : Language D) (label : D → ℚ)
    {d e : ℕ} (h : d ≤ e) (he : SpanCondition Γ e label) : SpanCondition Γ d label := by
  have hle : coveredEvaluationSpace Γ e label ≤
      (coveredEvaluationSpace Γ d label).comap (monomialTruncation h) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  exact hle he

theorem not_spanCondition_mono [Fintype D] (Γ : Language D) (label : D → ℚ)
    {d e : ℕ} (h : d ≤ e) (hd : ¬ SpanCondition Γ d label) :
    ¬ SpanCondition Γ e label := fun he => hd (spanCondition_mono Γ label h he)

theorem boundedMonomial_zero_val (α : BoundedMonomial X 0) : α.val = 0 := by
  classical
  ext x
  change α.val x = 0
  have hx : α.val x ≤ α.val.sum (fun _ k => k) := by
    by_cases hz : α.val x = 0
    · simp [hz]
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hz)
  exact Nat.eq_zero_of_le_zero (hx.trans α.property)

@[simp]
theorem evaluationVector_zero (label : D → ℚ) (φ : X → D) :
    evaluationVector 0 label φ = fun _ => 1 := by
  funext α
  simp [evaluationVector, boundedMonomial_zero_val α]

/-- The paper's degree-zero criterion: the covered set is nonempty. -/
theorem spanCondition_zero_iff [Fintype D] (Γ : Language D) (label : D → ℚ) :
    SpanCondition Γ 0 label ↔ ∃ e : endomorphisms Γ, Covered Γ e := by
  classical
  constructor
  · intro hs
    by_contra hn
    have hset : {v | ∃ e : endomorphisms Γ, Covered Γ e ∧
        evaluationVector 0 label e.val = v} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨e, he, _⟩
      exact hn ⟨e, he⟩
    change evaluationVector 0 label id ∈ Submodule.span ℚ _ at hs
    rw [hset, Submodule.span_empty] at hs
    have hz : evaluationVector 0 label id = 0 := hs
    have hcoord := congrFun hz (⟨0, by simp⟩ : BoundedMonomial D 0)
    simp at hcoord
  · rintro ⟨e, he⟩
    exact Submodule.subset_span ⟨e, he, by simp⟩

noncomputable def vandermondePolynomial {n : ℕ} (enumeration : D ≃ Fin n) :
    MvPolynomial D ℚ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (MvPolynomial.X (enumeration.symm j) - MvPolynomial.X (enumeration.symm i))

theorem evaluate_vandermondePolynomial {n : ℕ} (enumeration : D ≃ Fin n)
    (label : D → ℚ) (φ : D → D) :
    evaluate label φ (vandermondePolynomial enumeration) =
      Matrix.det (Matrix.vandermonde (fun i => label (φ (enumeration.symm i)))) := by
  simp [evaluate, vandermondePolynomial, Matrix.det_vandermonde]

theorem evaluate_vandermondePolynomial_ne_zero_iff {n : ℕ}
    (enumeration : D ≃ Fin n) (label : D → ℚ) (hl : Function.Injective label)
    (φ : D → D) :
    evaluate label φ (vandermondePolynomial enumeration) ≠ 0 ↔ Function.Injective φ := by
  rw [evaluate_vandermondePolynomial, Matrix.det_vandermonde_ne_zero_iff]
  constructor
  · intro hinj a b hab
    have he := hinj (show label (φ (enumeration.symm (enumeration a))) =
        label (φ (enumeration.symm (enumeration b))) by simpa using congrArg label hab)
    exact enumeration.injective he
  · intro hφ
    exact hl.comp (hφ.comp enumeration.symm.injective)

theorem sum_fin_card_Ioi (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i),
    Finset.sum_range_reflect (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

theorem vandermondePolynomial_totalDegree_le {n : ℕ} (enumeration : D ≃ Fin n) :
    (vandermondePolynomial enumeration).totalDegree ≤ n.choose 2 := by
  classical
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    (∑ i : Fin n, (∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X (enumeration.symm j) -
        MvPolynomial.X (enumeration.symm i) : MvPolynomial D ℚ)).totalDegree) ≤
        ∑ i : Fin n, (Finset.Ioi i).card := by
      apply Finset.sum_le_sum
      intro i _
      apply (MvPolynomial.totalDegree_finset_prod _ _).trans
      calc
        (∑ j ∈ Finset.Ioi i, (MvPolynomial.X (enumeration.symm j) -
          MvPolynomial.X (enumeration.symm i) : MvPolynomial D ℚ).totalDegree) ≤
            ∑ j ∈ Finset.Ioi i, 1 := by
          apply Finset.sum_le_sum
          intro j _
          exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
        _ = (Finset.Ioi i).card := by simp
    _ = n.choose 2 := sum_fin_card_Ioi n

/-- The Vandermonde polynomial separates the identity from all covered maps
whenever the full singleton expansion has no Taylor polymorphism. -/
theorem not_spanCondition_at_choose_two [Fintype D]
    (Γ : Language D) (label : D → ℚ) (hl : Function.Injective label)
    (hnot : ¬ HasTaylor Γ) :
    ¬ SpanCondition Γ ((Fintype.card D).choose 2) label := by
  classical
  intro hspan
  let enumeration := Fintype.equivFin D
  let Δ := vandermondePolynomial enumeration
  have hdegree : Δ.totalDegree ≤ (Fintype.card D).choose 2 :=
    vandermondePolynomial_totalDegree_le enumeration
  obtain ⟨weights, hidentity⟩ := spanCondition_gives_canonical_identity Γ _ label hspan
  have hnonzero : MvPolynomial.eval label Δ ≠ 0 := by
    exact (evaluate_vandermondePolynomial_ne_zero_iff enumeration label hl id).mpr
      Function.injective_id
  have hzero (e : CoveredEndomorphism Γ) :
      MvPolynomial.eval (label ∘ e.val.val) Δ = 0 := by
    by_contra he
    have hinj : Function.Injective e.val.val :=
      (evaluate_vandermondePolynomial_ne_zero_iff enumeration label hl e.val.val).mp he
    exact hnot (hasTaylor_of_injective_covered Γ e.val e.property hinj)
  apply hnonzero
  rw [hidentity Δ hdegree]
  exact Finset.sum_eq_zero (fun e _ => by rw [hzero e, mul_zero])

theorem hasTaylor_iff_spanCondition_all [Fintype D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hl : Function.Injective label) :
    HasTaylor Γ ↔ ∀ d : ℕ, SpanCondition Γ d label := by
  constructor
  · exact fun h d => spanCondition_of_hasTaylor Γ d label h
  · intro h
    by_contra hn
    exact not_spanCondition_at_choose_two Γ label hl hn (h _)

/-- The first failing degree; infinity means that no degree fails. -/
noncomputable def degreeThreshold [Fintype D] (Γ : Language D) (label : D → ℚ) : WithTop ℕ :=
  if h : ∃ d : ℕ, ¬ SpanCondition Γ d label then (Nat.find h : ℕ) else ⊤

theorem spanCondition_iff_lt_degreeThreshold [Fintype D]
    (Γ : Language D) (label : D → ℚ) (d : ℕ) :
    SpanCondition Γ d label ↔ (d : WithTop ℕ) < degreeThreshold Γ label := by
  classical
  unfold degreeThreshold
  split_ifs with h
  · apply Iff.trans ?_ (show d < Nat.find h ↔
        (d : WithTop ℕ) < (Nat.find h : WithTop ℕ) from WithTop.coe_lt_coe.symm)
    constructor
    · intro hd
      by_contra hn
      exact Nat.find_spec h (spanCondition_mono Γ label (Nat.le_of_not_gt hn) hd)
    · intro hd
      exact not_not.mp (Nat.find_min h hd)
  · exact ⟨fun _ => WithTop.coe_lt_top d,
      fun _ => not_not.mp (fun hn => h ⟨d, hn⟩)⟩

theorem degreeThreshold_eq_top_iff [Fintype D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hl : Function.Injective label) :
    degreeThreshold Γ label = ⊤ ↔ HasTaylor Γ := by
  classical
  rw [hasTaylor_iff_spanCondition_all Γ label hl]
  unfold degreeThreshold
  split_ifs with h
  · constructor
    · intro heq
      exact False.elim ((show (Nat.find h : WithTop ℕ) ≠ ⊤ from WithTop.coe_ne_top) heq)
    · intro hall
      obtain ⟨d, hd⟩ := h
      exact False.elim (hd (hall d))
  · exact ⟨fun _ d => not_not.mp (fun hn => h ⟨d, hn⟩), fun _ => rfl⟩

theorem degreeThreshold_le_choose_two [Fintype D]
    (Γ : Language D) (label : D → ℚ) (hl : Function.Injective label)
    (hnot : ¬ HasTaylor Γ) :
    degreeThreshold Γ label ≤ ((Fintype.card D).choose 2 : ℕ) := by
  classical
  have hfail := not_spanCondition_at_choose_two Γ label hl hnot
  have hex : ∃ d : ℕ, ¬ SpanCondition Γ d label := ⟨_, hfail⟩
  rw [degreeThreshold, dif_pos hex]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' hex hfail)

end ImpDichotomy
