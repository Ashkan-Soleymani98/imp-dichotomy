import ImpDichotomy.Reconstruction.SemilatticeProjections
import ImpDichotomy.Reconstruction.PolynomialCoordinates

/-! # The Boolean sharpness examples of Supplement B.1, in every positive degree -/

namespace ImpDichotomy.Examples.SemilatticeSharpness

open Reconstruction
open scoped Classical BigOperators

abbrev Variables (d : ℕ) := Option (Fin d)

def graph (d : ℕ) : Set (Variables d → Bool) :=
  {φ | φ none=true ↔ ∀ i : Fin d,φ (some i)=true}

def lowerCone (d : ℕ) : Set (Variables d → Bool) :=
  {φ | ∀ i : Fin d,φ none≤φ (some i)}

def extra (d : ℕ) : Variables d → Bool := fun x => x.isSome
def label (b : Bool) : ℚ := if b then 1 else 0

theorem bool_inf_true (a b : Bool) : a⊓b=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

theorem bool_true_le (b : Bool) : true≤b ↔ b=true := by cases b <;> decide

theorem graph_subset_lowerCone (d : ℕ) : graph d⊆lowerCone d := by
  intro φ hφ i
  change φ none=true ↔ ∀ i : Fin d,φ (some i)=true at hφ
  cases hy : φ none with
  | false => simp [hy]
  | true => rw [hφ.mp hy i]

theorem graph_inf_closed (d : ℕ) : ∀ φ∈graph d,∀ ψ∈graph d,φ⊓ψ∈graph d := by
  intro φ hφ ψ hψ
  change φ none=true ↔ ∀ i : Fin d,φ (some i)=true at hφ
  change ψ none=true ↔ ∀ i : Fin d,ψ (some i)=true at hψ
  change φ none⊓ψ none=true ↔ ∀ i : Fin d,φ (some i)⊓ψ (some i)=true
  simp only [bool_inf_true]
  rw [hφ,hψ]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem lowerCone_inf_closed (d : ℕ) : ∀ φ∈lowerCone d,∀ ψ∈lowerCone d,φ⊓ψ∈lowerCone d := by
  intro φ hφ ψ hψ i
  exact inf_le_inf (hφ i) (hψ i)

theorem extra_mem_lowerCone (d : ℕ) : extra d∈lowerCone d := by
  intro i
  change false≤true
  decide

theorem extra_not_mem_graph (d : ℕ) : extra d∉graph d := by
  simp [graph,extra]

theorem lowerCone_cases (d : ℕ) {φ : Variables d → Bool} (hφ : φ∈lowerCone d) :
    φ∈graph d ∨ φ=extra d := by
  by_cases hg : φ∈graph d
  · exact Or.inl hg
  · have hy : φ none=false := by
      cases he : φ none with
      | false => rfl
      | true =>
        exfalso
        apply hg
        change φ none=true ↔ ∀ i : Fin d,φ (some i)=true
        simp only [he,true_iff]
        intro i
        have h := hφ i
        apply (bool_true_le _).mp
        simpa only [he] using h
    have hx : ∀ i : Fin d,φ (some i)=true := by
      by_contra hn
      apply hg
      change φ none=true ↔ ∀ i : Fin d,φ (some i)=true
      simp [hy,hn]
    right
    funext x
    cases x with
    | none => exact hy
    | some i => exact hx i

theorem extra_projection_repair (d : ℕ) (U : Finset (Variables d)) (hU : U.card≤d) :
    ∃ ψ∈graph d,∀ x∈U,ψ x=extra d x := by
  obtain ⟨x,hx⟩ : ∃ x : Variables d,x∉U := by
    by_contra hn
    push_neg at hn
    have heq : U=Finset.univ := Finset.eq_univ_iff_forall.mpr hn
    have hc : U.card=d+1 := by rw [heq]; simp [Variables]
    omega
  cases x with
  | none =>
    refine ⟨fun _ => true,by simp [graph],?_⟩
    intro x hmem
    cases x with
    | none => exact False.elim (hx hmem)
    | some i => rfl
  | some i =>
    let ψ := Function.update (extra d) (some i) false
    have hy : ψ none=false := by simp [ψ,extra]
    have hall : ¬∀ j : Fin d,ψ (some j)=true := by
      intro h
      have hi := h i
      simp [ψ] at hi
    refine ⟨ψ,?_,?_⟩
    · change ψ none=true ↔ ∀ j : Fin d,ψ (some j)=true
      simp [hy,hall]
    · intro x hmem
      have hne : x≠some i := by intro h; subst x; exact hx hmem
      simp [ψ,hne]

theorem projections_agree (d : ℕ) (U : Finset (Variables d)) (hU : U.card≤d) :
    relationProjection U (lowerCone d)=relationProjection U (graph d) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨φ,hφ,rfl⟩
    rcases lowerCone_cases d hφ with h | rfl
    · exact ⟨φ,h,rfl⟩
    · obtain ⟨ψ,hψ,hagree⟩ := extra_projection_repair d U hU
      exact ⟨ψ,hψ,funext (fun x => hagree x.val x.property)⟩
  · exact Set.image_mono (graph_subset_lowerCone d)

noncomputable def witness (d : ℕ) : MvPolynomial (Variables d) ℚ :=
  MvPolynomial.X none-∏ i : Fin d,MvPolynomial.X (some i)

theorem witness_degree (d : ℕ) (hd : 1≤d) : (witness d).totalDegree≤d := by
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simpa using hd
  · exact (MvPolynomial.totalDegree_finset_prod Finset.univ (fun i : Fin d => MvPolynomial.X (some i))).trans
      (by simp)

theorem label_product (d : ℕ) (φ : Variables d → Bool) :
    (∏ i : Fin d,label (φ (some i)))=if ∀ i : Fin d,φ (some i)=true then 1 else 0 := by
  by_cases h : ∀ i : Fin d,φ (some i)=true
  · simp [h,label]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [label,Bool.eq_false_of_not_eq_true hi]

theorem witness_eval (d : ℕ) (φ : Variables d → Bool) :
    MvPolynomial.eval (label ∘ φ) (witness d)=label (φ none)-∏ i : Fin d,label (φ (some i)) := by
  simp [witness,Function.comp_def]

theorem witness_graph_zero (d : ℕ) (φ : Variables d → Bool) (hφ : φ∈graph d) :
    MvPolynomial.eval (label ∘ φ) (witness d)=0 := by
  change φ none=true ↔ ∀ i : Fin d,φ (some i)=true at hφ
  rw [witness_eval,label_product]
  by_cases hy : φ none=true
  · simp [hφ.mp hy,hy,label]
  · have hall : ¬∀ i : Fin d,φ (some i)=true := fun h => hy (hφ.mpr h)
    simp [hall,Bool.eq_false_of_not_eq_true hy,label]

theorem witness_extra (d : ℕ) : MvPolynomial.eval (label ∘ extra d) (witness d)= -1 := by
  rw [witness_eval]
  simp [extra,label]

theorem extra_not_mem_graph_span (d : ℕ) (hd : 1≤d) :
    evaluationVector d label (extra d)∉numericalSpan d label (graph d) := by
  intro hmem
  have hker := numericalSpan_le_polynomial_ker d (witness d) (witness_degree d hd) label
    (graph d) (witness_graph_zero d)
  have h : polynomialFunctional d (witness d) (witness_degree d hd) (evaluationVector d label (extra d))=0 := hker hmem
  rw [polynomialFunctional_evaluation,witness_extra] at h
  norm_num at h

theorem numerical_spans_differ (d : ℕ) (hd : 1≤d) :
    numericalSpan d label (lowerCone d)≠numericalSpan d label (graph d) := by
  intro h
  apply extra_not_mem_graph_span d hd
  rw [← h]
  exact Submodule.subset_span ⟨extra d,extra_mem_lowerCone d,rfl⟩

theorem indicator_spans_differ (d : ℕ) (hd : 1≤d) :
    indicatorSpan d (lowerCone d)≠indicatorSpan d (graph d) := by
  intro h
  exact numerical_spans_differ d hd (numericalSpan_eq_of_indicatorSpan_eq d label _ _ h)

theorem sharp_projection_bound (d : ℕ) (hd : 1≤d) :
    graph d⊆lowerCone d ∧
      (∀ φ∈graph d,∀ ψ∈graph d,φ⊓ψ∈graph d) ∧
      (∀ φ∈lowerCone d,∀ ψ∈lowerCone d,φ⊓ψ∈lowerCone d) ∧
      (∀ U : Finset (Variables d),U.card≤d → relationProjection U (lowerCone d)=relationProjection U (graph d)) ∧
      numericalSpan d label (lowerCone d)≠numericalSpan d label (graph d) :=
  ⟨graph_subset_lowerCone d,graph_inf_closed d,lowerCone_inf_closed d,projections_agree d,numerical_spans_differ d hd⟩

end ImpDichotomy.Examples.SemilatticeSharpness
