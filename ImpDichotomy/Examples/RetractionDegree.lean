import ImpDichotomy.PartialAdditionCovers
import ImpDichotomy.DegreeOneEvaluation
import ImpDichotomy.Complexity.DegreeClassification
import Mathlib.Data.ZMod.Basic

/-! # Appendix C.4: a retraction can increase the degree of a query -/

namespace ImpDichotomy.Examples.RetractionDegree

open Complexity
open scoped Classical BigOperators

abbrev Group := ZMod 2 × ZMod 3

def embed (a : Fin 3) : Group := ![(0,0),(1,0),(0,1)] a
def relation : Finset (Fin 3 → Fin 3) :=
  {![0,0,0],![0,1,1],![1,0,1],![1,1,0],![0,2,2],![2,0,2]}
def language : Language (Fin 3) := ternaryLanguage relation
def label (a : Fin 3) : ℚ := a.val
def e0 : Fin 3 → Fin 3 := ![0,1,0]
def e1 : Fin 3 → Fin 3 := ![0,1,1]
def rho : Fin 3 → Fin 3 := ![0,0,2]
def A : Finset (Fin 3) := {0,1}
def B : Finset (Fin 3) := {0,2}

@[simp] theorem embed_zero : embed (0 : Fin 3)=(0 : Group) := by simp [embed]
theorem embed_injective : Function.Injective embed := by decide
theorem relation_iff_add (a : Fin 3 → Fin 3) :
    a∈relation ↔ embed (a 0)+embed (a 1)=embed (a 2) := by revert a; decide

theorem language_eq_embedding : language=PartialAddition.embeddingLanguage embed := by
  apply congrArg ternaryLanguage
  ext a
  simpa only [PartialAddition.embeddingTable,Finset.mem_filter,Finset.mem_univ,true_and] using relation_iff_add a

theorem e0_preserves : IsEndomorphism language e0 := by
  dsimp only [IsEndomorphism,language,ternaryLanguage]
  decide
theorem e1_preserves : IsEndomorphism language e1 := by
  dsimp only [IsEndomorphism,language,ternaryLanguage]
  decide
theorem rho_preserves : IsEndomorphism language rho := by
  dsimp only [IsEndomorphism,language,ternaryLanguage]
  decide

def e0Endomorphism : endomorphisms language := ⟨e0,e0_preserves⟩
def e1Endomorphism : endomorphisms language := ⟨e1,e1_preserves⟩
def rhoEndomorphism : endomorphisms language := ⟨rho,rho_preserves⟩

def horizontal : AddSubgroup Group where
  carrier := {x | x.2=0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x.2+y.2=0; rw [hx,hy]; rfl
  neg_mem' := by intro x hx; change -x.2=0; rw [hx]; rfl

theorem horizontal_subset_image : (horizontal : Set Group)⊆(↑(PartialAddition.image embed) : Set Group) := by
  intro x hx
  apply (PartialAddition.mem_image embed x).mpr
  have h : ∀ x : Group,x.2=0 → ∃ a : Fin 3,embed a=x := by decide
  exact h x hx

theorem doubling_in_image (a b : Fin 3) (h : embed a+embed a=embed b) : a∈A := by
  revert a b
  decide

theorem covered_iff_range_in_A (e : endomorphisms language) :
    Covered language e ↔ ∀ a,e.val a∈A := by
  revert e
  rw [language_eq_embedding]
  intro e
  rw [PartialAddition.covered_iff_subgroup_range embed embed_injective 0 embed_zero]
  constructor
  · rintro ⟨G,hG,hrange⟩ a
    obtain ⟨b,hb⟩ := (PartialAddition.mem_image embed _).mp (hG (G.add_mem (hrange a) (hrange a)))
    exact doubling_in_image (e.val a) b hb.symm
  · intro h
    refine ⟨horizontal,horizontal_subset_image,?_⟩
    intro a
    have ha := h a
    have hfinite : ∀ a : Fin 3,a∈A → embed a∈horizontal := by
      change ∀ a : Fin 3,a∈A → (embed a).2=0
      decide
    exact hfinite (e.val a) ha

theorem e0_covered : Covered language e0Endomorphism := by
  apply (covered_iff_range_in_A _).mpr
  decide
theorem e1_covered : Covered language e1Endomorphism := by
  apply (covered_iff_range_in_A _).mpr
  decide

theorem degree_one_reconstruction :
    evaluationVector 1 label id =
      evaluationVector 1 label e1+evaluationVector 1 label e1-evaluationVector 1 label e0 := by
  apply evaluationVector_one_affine
  intro a
  fin_cases a <;> norm_num [label,e0,e1]

theorem spanCondition_one : SpanCondition language 1 label := by
  rw [SpanCondition,degree_one_reconstruction]
  apply Submodule.sub_mem
  · apply Submodule.add_mem <;>
      exact Submodule.subset_span ⟨e1Endomorphism,e1_covered,rfl⟩
  · exact Submodule.subset_span ⟨e0Endomorphism,e0_covered,rfl⟩

noncomputable def quadratic : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 2*(MvPolynomial.X 2-1)

theorem quadratic_degree : quadratic.totalDegree≤2 := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply Nat.add_le_add (b := 1) (d := 1)
  · exact le_of_eq (MvPolynomial.totalDegree_X (R := ℚ) (2 : Fin 3))
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    simp

@[simp] theorem quadratic_eval (f : Fin 3 → Fin 3) :
    MvPolynomial.eval (label ∘ f) quadratic = label (f 2)*(label (f 2)-1) := by
  simp [quadratic,Function.comp_def]

theorem quadratic_covered_zero (e : endomorphisms language) (he : Covered language e) :
    MvPolynomial.eval (label ∘ e.val) quadratic=0 := by
  have h := (covered_iff_range_in_A e).mp he 2
  rw [quadratic_eval]
  rcases Finset.mem_insert.mp h with h | h
  · rw [h]; norm_num [label]
  · rw [Finset.mem_singleton.mp h]; norm_num [label]

theorem quadratic_identity : MvPolynomial.eval label quadratic=2 := by
  simpa only [Function.comp_id] using quadratic_eval id |>.trans (by norm_num [label])

theorem not_spanCondition_two : ¬SpanCondition language 2 label := by
  intro hspan
  obtain ⟨w,hw⟩ := spanCondition_gives_canonical_identity language 2 label hspan
  have h := hw quadratic quadratic_degree
  have hz : (∑ e : CoveredEndomorphism language,
      w e*MvPolynomial.eval (label ∘ e.val.val) quadratic)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [quadratic_covered_zero e.val e.property,mul_zero]
  rw [quadratic_identity,hz] at h
  norm_num at h

theorem spanCondition_iff (d : ℕ) : SpanCondition language d label ↔ d<2 := by
  constructor
  · intro h
    by_contra hn
    exact not_spanCondition_two (spanCondition_mono language label (Nat.le_of_not_gt hn) h)
  · intro hd
    exact spanCondition_mono language label (by omega : d≤1) spanCondition_one

theorem threshold_eq : degreeThreshold language label=(2 : WithTop ℕ) := by
  have hex : ∃ d : ℕ,¬SpanCondition language d label := ⟨2,not_spanCondition_two⟩
  rw [degreeThreshold,dif_pos hex]
  congr 1
  apply (Nat.find_eq_iff hex).mpr
  exact ⟨not_spanCondition_two,fun d hd hn => hn ((spanCondition_iff d).mpr hd)⟩

theorem label_injective : Function.Injective label := by
  intro a b h
  apply Fin.ext
  change (a.val : ℚ)=(b.val : ℚ) at h
  exact_mod_cast h

theorem generated_coNPComplete (d : ℕ) (hd : 2≤d) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage language d label) :=
  NegativeDichotomy.spanFailure_generated_coNPComplete language d (Equiv.refl (Fin 3))
    label label_injective (fun h => (Nat.not_lt_of_ge hd) ((spanCondition_iff d).mp h))

theorem rho_retraction : (∀ a,rho a∈B) ∧ ∀ b∈B,rho b=b := by decide

theorem rho_polynomial (a : Fin 3) : label (rho a)=label a*(label a-1) := by
  fin_cases a <;> norm_num [rho,label]

noncomputable def restrictedLanguage : Language B := language.induced B
def restrictedLabel (b : B) : ℚ := label b.val
def restrictedZero : B := ⟨0,by decide⟩
def restrictedTwo : B := ⟨2,by decide⟩

theorem restricted_eq_embedding :
    restrictedLanguage=PartialAddition.embeddingLanguage (fun b : B => embed b.val) := by
  rw [restrictedLanguage,language_eq_embedding,PartialAddition.induced_embedding_eq]

theorem restricted_covered_zero (e : endomorphisms restrictedLanguage)
    (he : Covered restrictedLanguage e) : ∀ b,e.val b=restrictedZero := by
  revert e
  rw [restricted_eq_embedding]
  intro e he b
  have hzero : (fun b : B => embed b.val) restrictedZero=0 := embed_zero
  obtain ⟨G,hG,hrange⟩ :=
    (PartialAddition.covered_iff_subgroup_range (fun b : B => embed b.val)
      (embed_injective.comp Subtype.val_injective) restrictedZero hzero e).mp he
  obtain ⟨c,hc⟩ := (PartialAddition.mem_image _ _).mp (hG (G.add_mem (hrange b) (hrange b)))
  have ha : (e.val b).val∈A := doubling_in_image (e.val b).val c.val hc.symm
  have hab : ∀ a : Fin 3,a∈A → a∈B → a=0 := by decide
  exact Subtype.ext (hab (e.val b).val ha (e.val b).property)

theorem restricted_not_spanCondition_one : ¬SpanCondition restrictedLanguage 1 restrictedLabel := by
  let α : BoundedMonomial B 1 := ⟨Finsupp.single restrictedTwo 1,by simp⟩
  let L : (BoundedMonomial B 1 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj α
  have hker : coveredEvaluationSpace restrictedLanguage 1 restrictedLabel≤LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    change evaluationVector 1 restrictedLabel e.val α=0
    simp [evaluationVector,α,restricted_covered_zero e he,restrictedLabel,restrictedZero,label]
  intro hspan
  have hz : evaluationVector 1 restrictedLabel id α=0 := hker hspan
  norm_num [evaluationVector,α,restrictedLabel,restrictedTwo,label] at hz

theorem restrictedLabel_injective : Function.Injective restrictedLabel :=
  label_injective.comp Subtype.val_injective

theorem restricted_generated_coNPComplete :
    CoNPComplete (BinaryInput.generatedMembershipLanguage restrictedLanguage 1 restrictedLabel) := by
  letI : Nonempty B := ⟨restrictedZero⟩
  exact NegativeDichotomy.spanFailure_generated_coNPComplete restrictedLanguage 1 (Fintype.equivFin B)
    restrictedLabel restrictedLabel_injective restricted_not_spanCondition_one

theorem not_hasTaylor : ¬HasTaylor language :=
  fun h => not_spanCondition_two (spanCondition_of_hasTaylor language 2 label h)

theorem restricted_not_hasTaylor : ¬HasTaylor restrictedLanguage := by
  letI : Nonempty B := ⟨restrictedZero⟩
  exact fun h => restricted_not_spanCondition_one
    (spanCondition_of_hasTaylor restrictedLanguage 1 restrictedLabel h)

theorem degree_threshold_changes_under_retraction :
    degreeThreshold language label=(2 : WithTop ℕ) ∧
      ¬SpanCondition restrictedLanguage 1 restrictedLabel ∧
      (∀ a,rho a∈B) ∧ (∀ b∈B,rho b=b) ∧
      (∀ a,label (rho a)=label a*(label a-1)) :=
  ⟨threshold_eq,restricted_not_spanCondition_one,rho_retraction.1,rho_retraction.2,rho_polynomial⟩

theorem linear_query_counterexample :
    (![0,0,0] : Fin 3 → Fin 3)∈relation ∧ ![1,1,0]∈relation ∧
      (1 : Fin 3)∉B ∧ label (1 : Fin 3)≠0 := by decide

theorem restricted_counterexample_impossible (t z : Fin 3) (ht : t∈B) (hz : z∈B)
    (hzero : (fun _ : Fin 3 => z)∈relation) (hdouble : ![t,t,z]∈relation) : t=0 ∧ z=0 := by
  revert t z
  decide

end ImpDichotomy.Examples.RetractionDegree
