import ImpDichotomy.PartialAdditionCovers
import ImpDichotomy.DegreeTwoEvaluation
import ImpDichotomy.Complexity.DegreeClassification
import Mathlib.Data.ZMod.Basic

/-! # Taylor covers larger than endomorphism images (Supplement D) -/

namespace ImpDichotomy.Examples.LargerTaylorCover

open Complexity
open scoped Classical BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev Group := ZMod 3 × ZMod 3
def embed (a : Fin 5) : Group := ![(0,0),(1,0),(2,0),(0,1),(1,1)] a
def relation : Finset (Fin 3 → Fin 5) :=
  {![0,0,0],![0,1,1],![1,0,1],![0,2,2],![2,0,2],![0,3,3],![3,0,3],![0,4,4],![4,0,4],
   ![1,1,2],![1,2,0],![2,1,0],![2,2,1],![1,3,4],![3,1,4],![2,4,3],![4,2,3]}
def language : Language (Fin 5) := ternaryLanguage relation
def label (a : Fin 5) : ℚ := a.val
def B : Finset (Fin 5) := {0,1,2}
def zero : Fin 5 → Fin 5 := ![0,0,0,0,0]
def alpha : Fin 5 → Fin 5 := ![0,1,2,0,1]
def beta : Fin 5 → Fin 5 := ![0,0,0,1,1]
def twiceBeta : Fin 5 → Fin 5 := ![0,0,0,2,2]
def gamma : Fin 5 → Fin 5 := ![0,1,2,1,2]
def maps : Fin 5 → Fin 5 → Fin 5 := ![zero,beta,twiceBeta,alpha,gamma]
def weights : Fin 5 → ℚ := ![3,-6,3,-2,3]

@[simp] theorem embed_zero : embed (0 : Fin 5)=(0 : Group) := by simp [embed]
theorem embed_injective : Function.Injective embed := by decide
theorem relation_iff_add (a : Fin 3 → Fin 5) :
    a∈relation ↔ embed (a 0)+embed (a 1)=embed (a 2) := by revert a; decide
theorem language_eq_embedding : language=PartialAddition.embeddingLanguage embed := by
  apply congrArg ternaryLanguage
  ext a
  simpa only [PartialAddition.embeddingTable,Finset.mem_filter,Finset.mem_univ,true_and] using relation_iff_add a

def horizontal : AddSubgroup Group where
  carrier := {x | x.2=0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x.2+y.2=0; rw [hx,hy]; rfl
  neg_mem' := by intro x hx; change -x.2=0; rw [hx]; rfl

theorem horizontal_subset_image : (horizontal : Set Group)⊆(↑(PartialAddition.image embed) : Set Group) := by
  intro x hx
  apply (PartialAddition.mem_image embed x).mpr
  have h : ∀ x : Group,x.2=0 → ∃ a : Fin 5,embed a=x := by decide
  exact h x hx

theorem doubling_in_image (a b : Fin 5) (h : embed a+embed a=embed b) : a∈B := by
  revert a b
  decide

theorem covered_iff_range_in_B (e : endomorphisms language) :
    Covered language e ↔ ∀ a,e.val a∈B := by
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
    have hfinite : ∀ a : Fin 5,a∈B → (embed a).2=0 := by decide
    exact hfinite (e.val a) (h a)

theorem maps_preserve (i : Fin 5) : IsEndomorphism language (maps i) := by
  intro symbol a ha
  fin_cases symbol
  change a∈relation at ha
  change (maps i ∘ a)∈relation
  simp only [relation,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> revert i <;> decide

def endomorphism (i : Fin 5) : endomorphisms language := ⟨maps i,maps_preserve i⟩

theorem maps_covered (i : Fin 5) : Covered language (endomorphism i) := by
  apply (covered_iff_range_in_B _).mpr
  change ∀ a,maps i a∈B
  revert i
  decide

theorem degree_two_reconstruction :
    evaluationVector 2 label id = ∑ i : Fin 5,weights i • evaluationVector 2 label (maps i) := by
  apply evaluationVector_two_weighted
  · norm_num [weights,Fin.sum_univ_succ]
  · intro a
    fin_cases a <;> norm_num [maps,weights,label,zero,alpha,beta,twiceBeta,gamma,Fin.sum_univ_succ]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [maps,weights,label,zero,alpha,beta,twiceBeta,gamma,Fin.sum_univ_succ]

theorem spanCondition_two : SpanCondition language 2 label := by
  rw [SpanCondition,degree_two_reconstruction]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨endomorphism i,maps_covered i,rfl⟩

noncomputable def cubic : MvPolynomial (Fin 5) ℚ :=
  MvPolynomial.X 3*(MvPolynomial.X 3-1)*(MvPolynomial.X 3-2)-
    MvPolynomial.X 4*(MvPolynomial.X 4-1)*(MvPolynomial.X 4-2)

theorem cubic_factor_degree (a : Fin 5) :
    (MvPolynomial.X a*(MvPolynomial.X a-1)*(MvPolynomial.X a-2) : MvPolynomial (Fin 5) ℚ).totalDegree≤3 := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply Nat.add_le_add (b := 2) (d := 1)
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    apply Nat.add_le_add (b := 1) (d := 1)
    · simp
    · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    rw [show (2 : MvPolynomial (Fin 5) ℚ)=MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
    simp

theorem cubic_degree : cubic.totalDegree≤3 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (cubic_factor_degree 3) (cubic_factor_degree 4))

@[simp] theorem cubic_eval (f : Fin 5 → Fin 5) :
    MvPolynomial.eval (label ∘ f) cubic =
      label (f 3)*(label (f 3)-1)*(label (f 3)-2)-
        label (f 4)*(label (f 4)-1)*(label (f 4)-2) := by
  simp [cubic,Function.comp_def]

theorem cubic_covered_zero (e : endomorphisms language) (he : Covered language e) :
    MvPolynomial.eval (label ∘ e.val) cubic=0 := by
  have h3 := (covered_iff_range_in_B e).mp he 3
  have h4 := (covered_iff_range_in_B e).mp he 4
  have hc (a : Fin 5) (ha : a∈B) : label a*(label a-1)*(label a-2)=0 := by
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [label]
  rw [cubic_eval,hc _ h3,hc _ h4,sub_self]

theorem cubic_identity : MvPolynomial.eval label cubic= -18 := by
  simpa only [Function.comp_id] using cubic_eval id |>.trans (by norm_num [label])

theorem not_spanCondition_three : ¬SpanCondition language 3 label := by
  intro hs
  obtain ⟨w,hw⟩ := spanCondition_gives_canonical_identity language 3 label hs
  have h := hw cubic cubic_degree
  have hz : (∑ e : CoveredEndomorphism language,w e*MvPolynomial.eval (label ∘ e.val.val) cubic)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [cubic_covered_zero e.val e.property,mul_zero]
  rw [cubic_identity,hz] at h
  norm_num at h

theorem spanCondition_iff (d : ℕ) : SpanCondition language d label ↔ d<3 := by
  constructor
  · intro h
    by_contra hn
    exact not_spanCondition_three (spanCondition_mono language label (Nat.le_of_not_gt hn) h)
  · intro hd
    exact spanCondition_mono language label (by omega : d≤2) spanCondition_two

theorem threshold_eq : degreeThreshold language label=(3 : WithTop ℕ) := by
  have hex : ∃ d : ℕ,¬SpanCondition language d label := ⟨3,not_spanCondition_three⟩
  rw [degreeThreshold,dif_pos hex]
  congr 1
  apply (Nat.find_eq_iff hex).mpr
  exact ⟨not_spanCondition_three,fun d hd hn => hn ((spanCondition_iff d).mpr hd)⟩

theorem label_injective : Function.Injective label := by
  intro a b h
  apply Fin.ext
  change (a.val : ℚ)=(b.val : ℚ) at h
  exact_mod_cast h

theorem generated_coNPComplete (d : ℕ) (hd : 3≤d) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage language d label) :=
  NegativeDichotomy.spanFailure_generated_coNPComplete language d (Equiv.refl (Fin 5))
    label label_injective (fun h => (Nat.not_lt_of_ge hd) ((spanCondition_iff d).mp h))

end ImpDichotomy.Examples.LargerTaylorCover
