import ImpDichotomy.Separation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Independence and row spaces of nonzero multiplicative features

Dedekind independence needs no identity in the source: nonzeroness of each
character supplies the final nonzero value. This applies to meet-closed
relations that need not have a greatest element.
-/

namespace ImpDichotomy.Reconstruction

open scoped Classical BigOperators

theorem linearIndependent_nonzero_multiplicative {A I : Type} [Mul A]
    (f : I → A → ℚ) (hmul : ∀ i x y,f i (x*y)=f i x*f i y)
    (hne : ∀ i,f i≠0) (hinj : Function.Injective f) : LinearIndependent ℚ f := by
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    intro c hc
    have h1 (i : I) (his : i∈s) : c i • f i=c i • f a := by
      funext x
      rw [← sub_eq_zero]
      apply ih (fun j => c j*f j x-c j*f a x) ?_ i his
      funext y
      calc
        (∑ j∈s,(c j*f j x-c j*f a x) • f j) y =
            (∑ j∈s,c j*f j x*f j y)-(∑ j∈s,c j*f a x*f j y) := by
          simp [sub_mul,Finset.sum_sub_distrib]
        _ = (∑ j∈insert a s,c j*f j x*f j y)-
            (∑ j∈insert a s,c j*f a x*f j y) := by
          simp only [Finset.sum_insert has]
          ring
        _ = (∑ j∈insert a s,c j*(f j x*f j y))-
            (∑ j∈insert a s,f a x*(c j*f j y)) := by
          congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
        _ = (∑ j∈insert a s,c j • f j) (x*y)-
            f a x*(∑ j∈insert a s,c j • f j) y := by
          simp [hmul,Finset.mul_sum]
        _ = 0 := by rw [hc]; simp
    have h3 (i : I) (his : i∈s) : c i=0 := by
      obtain ⟨x,hx⟩ : ∃ x,f i x≠f a x := by
        by_contra hn
        have heq : f i=f a := funext (by simpa using hn)
        exact has (hinj heq ▸ his)
      have h := congrFun (h1 i his) x
      change c i*f i x=c i*f a x at h
      have hz : c i*(f i x-f a x)=0 := by rw [mul_sub,h,sub_self]
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx)
    have h4 : c a=0 := by
      obtain ⟨x,hx⟩ : ∃ x,f a x≠0 := by
        by_contra hn
        apply hne a
        funext x
        simpa using (not_exists.mp hn x)
      have h := congrFun hc x
      have hs : (∑ i∈s,c i*f i x)=0 := Finset.sum_eq_zero (fun i hi => by rw [h3 i hi,zero_mul])
      have hz : c a*f a x=0 := by
        simpa only [Finset.sum_apply,Finset.sum_insert has,Pi.smul_apply,smul_eq_mul,hs,
          add_zero,Pi.zero_apply] using h
      exact (mul_eq_zero.mp hz).resolve_right hx
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h4
    · exact h3 i hi

theorem LinearIndependent.exists_linearMap_values {I V W : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {f : I → V} (hf : LinearIndependent ℚ f) (g : I → W) :
    ∃ T : V →ₗ[ℚ] W,∀ i,T (f i)=g i := by
  let S := Submodule.span ℚ (Set.range f)
  let L : S →ₗ[ℚ] W := (Finsupp.linearCombination ℚ g).comp hf.repr
  obtain ⟨T,hT⟩ := L.exists_extend
  refine ⟨T,fun i => ?_⟩
  let x : S := ⟨f i,Submodule.subset_span (Set.mem_range_self i)⟩
  have h := congrArg (fun F : S →ₗ[ℚ] W => F x) hT
  change T (f i)=Finsupp.linearCombination ℚ g (hf.repr x) at h
  rw [hf.repr_eq_single i x rfl,Finsupp.linearCombination_single,one_smul] at h
  exact h

theorem exists_multiplicative_feature_transfer {I A W : Type} [Mul A]
    [AddCommGroup W] [Module ℚ W]
    (f : I → A → ℚ) (g : I → W)
    (hmul : ∀ i x y,f i (x*y)=f i x*f i y)
    (hzero : ∀ i,f i=0 → g i=0)
    (heq : ∀ i j,f i=f j → g i=g j) :
    ∃ T : (A → ℚ) →ₗ[ℚ] W,∀ i,T (f i)=g i := by
  let E := {F : A → ℚ // F∈Set.range f ∧ F≠0}
  have hr : ∀ e : E,∃ i,f i=e.val := fun e => e.property.1
  choose rep hrep using hr
  have hli : LinearIndependent ℚ (fun e : E => e.val) :=
    linearIndependent_nonzero_multiplicative (fun e : E => e.val)
      (by
        intro e x y
        change e.val (x*y)=e.val x*e.val y
        rw [← hrep e]
        exact hmul (rep e) x y)
      (fun e => e.property.2) Subtype.val_injective
  obtain ⟨T,hT⟩ := LinearIndependent.exists_linearMap_values hli (fun e : E => g (rep e))
  refine ⟨T,fun i => ?_⟩
  by_cases hi : f i=0
  · rw [hi,map_zero,hzero i hi]
  · let e : E := ⟨f i,⟨Set.mem_range_self i,hi⟩⟩
    exact (hT e).trans (heq (rep e) i (hrep e))

noncomputable def featureRows {I A : Type} (f : I → A → ℚ) : Submodule ℚ (I → ℚ) :=
  Submodule.span ℚ (Set.range (fun a => fun i => f i a))

theorem featureRows_le_of_zero_and_equalities {I A B : Type} [Fintype A] [Mul A]
    (f : I → A → ℚ) (g : I → B → ℚ)
    (hmul : ∀ i x y,f i (x*y)=f i x*f i y)
    (hzero : ∀ i,f i=0 → g i=0)
    (heq : ∀ i j,f i=f j → g i=g j) : featureRows g≤featureRows f := by
  obtain ⟨T,hT⟩ := exists_multiplicative_feature_transfer f g hmul hzero heq
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  let L : (A → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj b).comp T
  have hrow : (fun i => g i b)=∑ a : A,L (Pi.single a 1) • (fun i => f i a) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [← linearFunctional_eq_sum L (f i)]
    change g i b=T (f i) b
    rw [hT]
  change (fun i => g i b)∈featureRows f
  rw [hrow]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self a)

end ImpDichotomy.Reconstruction
