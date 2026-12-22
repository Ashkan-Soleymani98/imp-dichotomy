import ImpDichotomy.Reconstruction.MultiplicativeFeatures
import ImpDichotomy.Reconstruction.Indicators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The invertible semilattice change of indicator coordinates -/

namespace ImpDichotomy.Reconstruction.Semilattice

open scoped Classical BigOperators

noncomputable def orderFeature {A : Type} [LE A] (a b : A) : ℚ := if a≤b then 1 else 0

theorem orderFeature_inf {A : Type} [SemilatticeInf A] (a b c : A) :
    orderFeature a (b⊓c)=orderFeature a b*orderFeature a c := by
  by_cases hb : a≤b <;> by_cases hc : a≤c <;> simp [orderFeature,le_inf_iff,hb,hc]

theorem orderFeature_nonzero {A : Type} [Preorder A] (a : A) : orderFeature a≠0 := by
  intro h
  have hh := congrFun h a
  norm_num [orderFeature] at hh

theorem orderFeature_injective {A : Type} [PartialOrder A] : Function.Injective (@orderFeature A _) := by
  intro a b h
  apply le_antisymm
  · by_contra hn
    have hh := congrFun h b
    simp [orderFeature,hn] at hh
  · by_contra hn
    have hh := congrFun h a
    simp [orderFeature,hn] at hh

theorem orderFeature_linearIndependent {A : Type} [SemilatticeInf A] :
    LinearIndependent ℚ (@orderFeature A _) := by
  letI : Mul A := ⟨fun x y => x⊓y⟩
  exact linearIndependent_nonzero_multiplicative orderFeature (fun a b c => orderFeature_inf a b c)
    orderFeature_nonzero orderFeature_injective

theorem orderFeature_span_eq_top {A : Type} [Fintype A] [SemilatticeInf A] :
    Submodule.span ℚ (Set.range (@orderFeature A _))=⊤ :=
  orderFeature_linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)

noncomputable def zetaTransform (A : Type) [Fintype A] [LE A] :
    (A → ℚ) →ₗ[ℚ] (A → ℚ) :=
  LinearMap.pi (fun a => ∑ b : A,orderFeature a b • LinearMap.proj b)

theorem zetaTransform_apply {A : Type} [Fintype A] [LE A] (v : A → ℚ) (a : A) :
    zetaTransform A v a=∑ b : A,orderFeature a b*v b := by
  simp [zetaTransform]

theorem zetaTransform_injective (A : Type) [Fintype A] [SemilatticeInf A] :
    Function.Injective (zetaTransform A) := by
  intro v w hvw
  have hz : zetaTransform A (v-w)=0 := by rw [map_sub,hvw,sub_self]
  let L : (A → ℚ) →ₗ[ℚ] ℚ := ∑ b : A,(v b-w b) • LinearMap.proj b
  have hker : Submodule.span ℚ (Set.range (@orderFeature A _))≤LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change L (orderFeature a)=0
    have h := congrFun hz a
    simpa [L,zetaTransform_apply,mul_comm] using h
  rw [orderFeature_span_eq_top] at hker
  funext b
  have h : L (Pi.single b 1)=0 := hker (Submodule.mem_top)
  have hz' : v b-w b=0 := by simpa [L,Pi.single_apply] using h
  exact sub_eq_zero.mp hz'

variable {X D : Type} [Fintype X] [Fintype D] [SemilatticeInf D]

abbrev FeatureIndex (X D : Type) (d : ℕ) := (S : SmallSupport X d) × (S.val → D)

noncomputable def adaptedFeature (d : ℕ) (φ : X → D) : FeatureIndex X D d → ℚ :=
  fun i => orderFeature i.2 (fun x => φ x.val)

noncomputable def adaptedTransform (d : ℕ) :
    IndicatorSpace X D d →ₗ[ℚ] (FeatureIndex X D d → ℚ) :=
  LinearMap.pi (fun i => (LinearMap.proj i.2).comp
    ((zetaTransform (i.1.val → D)).comp (LinearMap.proj i.1)))

theorem adaptedTransform_injective (d : ℕ) :
    Function.Injective (adaptedTransform (X := X) (D := D) d) := by
  intro v w h
  funext S
  apply zetaTransform_injective (S.val → D)
  funext a
  exact congrFun h ⟨S,a⟩

theorem adaptedTransform_indicator (d : ℕ) (φ : X → D) :
    adaptedTransform d (indicator d φ)=adaptedFeature d φ := by
  funext i
  change zetaTransform (i.1.val → D) (indicator d φ i.1) i.2=adaptedFeature d φ i
  rw [zetaTransform_apply]
  simp only [indicator]
  rw [Fintype.sum_eq_single (fun x : i.1.val => φ x.val)]
  · simp only [Pi.single_eq_same,mul_one]
    rfl
  · intro a ha
    simp [ha]

noncomputable def adaptedSpan (d : ℕ) (R : Set (X → D)) :
    Submodule ℚ (FeatureIndex X D d → ℚ) :=
  featureRows (fun i => fun φ : R => adaptedFeature d φ.val i)

theorem adaptedSpan_eq_map (d : ℕ) (R : Set (X → D)) :
    adaptedSpan d R=(indicatorSpan d R).map (adaptedTransform d) := by
  rw [indicatorSpan_eq_span_range,Submodule.map_span,← Set.range_comp]
  simp only [adaptedSpan,featureRows,Function.comp_def,adaptedTransform_indicator]

end ImpDichotomy.Reconstruction.Semilattice
