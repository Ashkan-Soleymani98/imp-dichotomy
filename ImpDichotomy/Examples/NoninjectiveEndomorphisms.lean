import ImpDichotomy.PartialAdditionEmbedding
import ImpDichotomy.DegreeOneEvaluation
import ImpDichotomy.Complexity.NegativeDichotomy
import ImpDichotomy.Complexity.AllSatisfiableCSP
import Mathlib.Data.ZMod.Basic

/-! # Noninjective endomorphisms do not suffice (Supplement C.2) -/

namespace ImpDichotomy.Examples.FourSquare

open Complexity
open scoped Classical

abbrev Group := ZMod 3 × ZMod 3

def embed (a : Fin 4) : Group := ((a.val%2 : ℕ),(a.val/2 : ℕ))

def relation : Finset (Fin 3 → Fin 4) :=
  {![0,0,0],![0,1,1],![1,0,1],![0,2,2],![2,0,2],![0,3,3],![3,0,3],![1,2,3],![2,1,3]}

def language : Language (Fin 4) := ternaryLanguage relation
def label (a : Fin 4) : ℚ := a.val
def projectionX : Fin 4 → Fin 4 := ![0,1,0,1]
def projectionY : Fin 4 → Fin 4 := ![0,0,2,2]

@[simp] theorem embed_zero : embed (0 : Fin 4)=(0 : Group) := by simp [embed]

theorem embed_injective : Function.Injective embed := by decide

theorem relation_iff_add (a : Fin 3 → Fin 4) :
    a∈relation ↔ embed (a 0)+embed (a 1)=embed (a 2) := by
  revert a
  decide

theorem language_eq_embedding : language=PartialAddition.embeddingLanguage embed := by
  apply congrArg ternaryLanguage
  ext a
  simpa only [PartialAddition.embeddingTable,Finset.mem_filter,Finset.mem_univ,true_and] using relation_iff_add a

theorem doubling_in_image (a b : Fin 4) (h : embed a+embed a=embed b) : a=0 := by
  revert a b
  decide

theorem projectionX_preserves : IsEndomorphism language projectionX := by
  dsimp only [IsEndomorphism,language,ternaryLanguage]
  decide
theorem projectionY_preserves : IsEndomorphism language projectionY := by
  dsimp only [IsEndomorphism,language,ternaryLanguage]
  decide
theorem zero_preserves : IsEndomorphism language (fun _ => 0) := by
  dsimp only [IsEndomorphism,language,ternaryLanguage]
  decide

def projectionXEndomorphism : endomorphisms language := ⟨projectionX,projectionX_preserves⟩
def projectionYEndomorphism : endomorphisms language := ⟨projectionY,projectionY_preserves⟩
def zeroEndomorphism : endomorphisms language := ⟨fun _ => 0,zero_preserves⟩

theorem projectionX_noninjective : ¬Function.Injective projectionX := by
  intro h
  exact (by decide : (0 : Fin 4)≠2) (h (a₁ := 0) (a₂ := 2) rfl)

theorem projectionY_noninjective : ¬Function.Injective projectionY := by
  intro h
  exact (by decide : (0 : Fin 4)≠1) (h (a₁ := 0) (a₂ := 1) rfl)

theorem zero_noninjective : ¬Function.Injective (zeroEndomorphism.val) := by
  intro h
  exact (by decide : (0 : Fin 4)≠1) (h (a₁ := 0) (a₂ := 1) rfl)

theorem endomorphism_zero (e : endomorphisms language) : e.val 0=0 := by
  have hz : (fun _ : Fin 3 => (0 : Fin 4))∈relation := by decide
  have h := e.property (0 : Fin 1) (fun _ => 0) hz
  have hgroup := (relation_iff_add _).mp h
  have hembed : embed (e.val 0)=0 := by
    apply add_left_cancel (a := embed (e.val 0))
    simpa using hgroup
  exact embed_injective hembed

theorem zero_covered : Covered language zeroEndomorphism := by
  let B : Finset (Fin 4) := {0}
  letI : Subsingleton B := ⟨by
    intro a b
    apply Subtype.ext
    exact (Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm⟩
  refine ⟨B,⟨⟨0,by simp [B]⟩,?_⟩,?_⟩
  · refine ⟨1,by decide,(fun a => a 0),?_,?_⟩
    · intro r rows hrows
      exact hrows 0
    · refine ⟨fun _ => rfl,?_⟩
      intro i
      exact ⟨fun _ => false,fun _ => true,rfl,rfl,fun _ _ => Subsingleton.elim _ _⟩
  · intro a
    simp [zeroEndomorphism,B]

theorem covered_iff_zero (e : endomorphisms language) : Covered language e ↔ e=zeroEndomorphism := by
  constructor
  · rintro ⟨B,hB,hrange⟩
    have h0 : (0 : Fin 4)∈B := (endomorphism_zero e) ▸ hrange 0
    have himage0 : (0 : Group)∈PartialAddition.image (fun a : B => embed a.val) :=
      (PartialAddition.mem_image _ _).mpr ⟨⟨0,h0⟩,embed_zero⟩
    have hTaylor : HasTaylor ((PartialAddition.embeddingLanguage embed).induced B) := by
      rw [← language_eq_embedding]
      exact hB.2
    obtain ⟨G,hG⟩ := (PartialAddition.hasTaylor_induced_embedding_iff_subgroup embed embed_injective B himage0).mp hTaylor
    have hzero (b : B) : b.val=0 := by
      have hb : embed b.val∈(G : Set Group) := by
        rw [← hG]
        exact (PartialAddition.mem_image _ _).mpr ⟨b,rfl⟩
      have hadd := G.add_mem hb hb
      change embed b.val+embed b.val∈(G : Set Group) at hadd
      rw [← hG] at hadd
      obtain ⟨c,hc⟩ := (PartialAddition.mem_image _ _).mp hadd
      exact doubling_in_image b.val c.val hc.symm
    apply Subtype.ext
    funext a
    exact hzero ⟨e.val a,hrange a⟩
  · rintro rfl
    exact zero_covered

theorem degree_one_reconstruction :
    evaluationVector 1 label id=evaluationVector 1 label projectionX+evaluationVector 1 label projectionY-
      evaluationVector 1 label zeroEndomorphism.val := by
  apply evaluationVector_one_affine
  intro a
  fin_cases a <;> norm_num [label,projectionX,projectionY,zeroEndomorphism]

noncomputable def noninjectiveSpace : Submodule ℚ (BoundedMonomial (Fin 4) 1 → ℚ) :=
  Submodule.span ℚ {v | ∃ e : endomorphisms language,¬Function.Injective e.val ∧ evaluationVector 1 label e.val=v}

theorem identity_mem_noninjectiveSpace : evaluationVector 1 label id∈noninjectiveSpace := by
  rw [degree_one_reconstruction]
  apply Submodule.sub_mem
  · apply Submodule.add_mem
    · exact Submodule.subset_span ⟨projectionXEndomorphism,projectionX_noninjective,rfl⟩
    · exact Submodule.subset_span ⟨projectionYEndomorphism,projectionY_noninjective,rfl⟩
  · exact Submodule.subset_span ⟨zeroEndomorphism,zero_noninjective,rfl⟩

theorem not_spanCondition_one : ¬SpanCondition language 1 label := by
  let a : BoundedMonomial (Fin 4) 1 := ⟨Finsupp.single 1 1,by simp⟩
  let L : (BoundedMonomial (Fin 4) 1 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj a
  have hker : coveredEvaluationSpace language 1 label≤LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    have h := (covered_iff_zero e).mp he
    rw [h]
    change evaluationVector 1 label zeroEndomorphism.val a=0
    simp [evaluationVector,a,zeroEndomorphism,label]
  intro h
  have hz : evaluationVector 1 label id a=0 := hker h
  norm_num [evaluationVector,a,label] at hz

theorem noninjective_reconstruction_does_not_imply_span :
    evaluationVector 1 label id∈noninjectiveSpace ∧ ¬SpanCondition language 1 label :=
  ⟨identity_mem_noninjectiveSpace,not_spanCondition_one⟩

theorem generatedMembership_coNPComplete : CoNPComplete (BinaryInput.generatedMembershipLanguage language 1 label) := by
  apply NegativeDichotomy.spanFailure_generated_coNPComplete language 1 (Equiv.refl (Fin 4)) label _ not_spanCondition_one
  intro a b h
  apply Fin.ext
  change (a.val : ℚ)=(b.val : ℚ) at h
  exact_mod_cast h

theorem every_instance_satisfiable {X : Type} (P : Instance language X) : P.Solutions.Nonempty := by
  refine ⟨fun _ => 0,?_⟩
  intro c _
  apply (relation_iff_add _).mpr
  simp [Function.comp_def]

theorem satisfiability_inP : InP (CSPBinary.satisfiabilityLanguage language) :=
  CSPBinary.satisfiability_inP_of_all_inputs_satisfiable language (fun q => every_instance_satisfiable q.instance)

end ImpDichotomy.Examples.FourSquare
