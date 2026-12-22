import ImpDichotomy.Reconstruction.SemilatticeFeatures
import ImpDichotomy.Reconstruction.Numerical

/-! # Semilattice reconstruction from d+1-coordinate projections (Supplement B.1) -/

namespace ImpDichotomy.Reconstruction.Semilattice

open scoped Classical BigOperators

variable {X D : Type} [Fintype X] [Fintype D] [SemilatticeInf D]

theorem adaptedFeature_values (d : ℕ) (φ : X → D) (i : FeatureIndex X D d) :
    adaptedFeature d φ i=0 ∨ adaptedFeature d φ i=1 := by
  simp only [adaptedFeature,orderFeature]
  split_ifs <;> simp

theorem adaptedFeature_eq_one_iff (d : ℕ) (φ : X → D) (i : FeatureIndex X D d) :
    adaptedFeature d φ i=1 ↔ ∀ x : i.1.val,i.2 x≤φ x.val := by
  simp [adaptedFeature,orderFeature,Pi.le_def]

theorem adaptedFeature_eq_zero_iff (d : ℕ) (φ : X → D) (i : FeatureIndex X D d) :
    adaptedFeature d φ i=0 ↔ ∃ x : i.1.val,¬i.2 x≤φ x.val := by
  simp [adaptedFeature,orderFeature,Pi.le_def]

theorem adaptedFeature_agree (d : ℕ) (φ ψ : X → D) (i : FeatureIndex X D d)
    (h : ∀ x∈i.1.val,φ x=ψ x) : adaptedFeature d φ i=adaptedFeature d ψ i := by
  apply congrArg (orderFeature i.2)
  funext x
  exact h x.val x.property

theorem adaptedFeature_inf (d : ℕ) (φ ψ : X → D) (i : FeatureIndex X D d) :
    adaptedFeature d (φ⊓ψ) i=adaptedFeature d φ i*adaptedFeature d ψ i :=
  orderFeature_inf i.2 (fun x => φ x.val) (fun x => ψ x.val)

theorem exists_agree_of_projection_subset {R R' : Set (X → D)} (U : Finset X)
    (hp : relationProjection U R⊆relationProjection U R') {φ : X → D} (hφ : φ∈R) :
    ∃ ψ∈R',∀ x∈U,ψ x=φ x := by
  obtain ⟨ψ,hψ,heq⟩ := hp ⟨φ,hφ,rfl⟩
  exact ⟨ψ,hψ,fun x hx => congrFun heq ⟨x,hx⟩⟩

theorem transfer_feature_difference (d : ℕ) (R R' : Set (X → D))
    (hp : ∀ U : Finset X,U.card≤d+1 → relationProjection U R⊆relationProjection U R')
    {φ : X → D} (hφ : φ∈R) (i j : FeatureIndex X D d)
    (hi : adaptedFeature d φ i=1) (hj : adaptedFeature d φ j=0) :
    ∃ ψ∈R',adaptedFeature d ψ i=1 ∧ adaptedFeature d ψ j=0 := by
  obtain ⟨x,hx⟩ := (adaptedFeature_eq_zero_iff d φ j).mp hj
  let U := insert x.val i.1.val
  have hU : U.card≤d+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right i.1.property 1)
  obtain ⟨ψ,hψ,hagree⟩ := exists_agree_of_projection_subset U (hp U hU) hφ
  refine ⟨ψ,hψ,?_,?_⟩
  · rw [adaptedFeature_agree d ψ φ i (fun y hy => hagree y (Finset.mem_insert_of_mem hy))]
    exact hi
  · apply (adaptedFeature_eq_zero_iff d ψ j).mpr
    refine ⟨x,?_⟩
    rw [hagree x.val (Finset.mem_insert_self _ _)]
    exact hx

theorem adaptedSpan_le_of_small_projections (d : ℕ) (R R' : Set (X → D))
    (hclosed : ∀ φ∈R',∀ ψ∈R',φ⊓ψ∈R')
    (hp : ∀ U : Finset X,U.card≤d+1 → relationProjection U R⊆relationProjection U R') :
    adaptedSpan d R≤adaptedSpan d R' := by
  letI : Fintype R' := Fintype.ofFinite _
  letI : Mul R' := ⟨fun φ ψ => ⟨φ.val⊓ψ.val,hclosed φ.val φ.property ψ.val ψ.property⟩⟩
  apply featureRows_le_of_zero_and_equalities
  · intro i φ ψ
    exact adaptedFeature_inf d φ.val ψ.val i
  · intro i hz
    funext φ
    change adaptedFeature d φ.val i=0
    have hS : i.1.val.card≤d+1 := i.1.property.trans (by omega)
    obtain ⟨ψ,hψ,hagree⟩ := exists_agree_of_projection_subset i.1.val (hp i.1.val hS) φ.property
    rw [← adaptedFeature_agree d ψ φ.val i hagree]
    exact congrFun hz ⟨ψ,hψ⟩
  · intro i j heq
    funext φ
    change adaptedFeature d φ.val i=adaptedFeature d φ.val j
    by_contra hn
    have hcases :
        (adaptedFeature d φ.val i=1 ∧ adaptedFeature d φ.val j=0) ∨
          (adaptedFeature d φ.val j=1 ∧ adaptedFeature d φ.val i=0) := by
      rcases adaptedFeature_values d φ.val i with hi | hi <;>
        rcases adaptedFeature_values d φ.val j with hj | hj <;> simp_all
    rcases hcases with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · obtain ⟨ψ,hψ,hψi,hψj⟩ := transfer_feature_difference d R R' hp φ.property i j hi hj
      have h := congrFun heq ⟨ψ,hψ⟩
      change adaptedFeature d ψ i=adaptedFeature d ψ j at h
      rw [hψi,hψj] at h
      norm_num at h
    · obtain ⟨ψ,hψ,hψj,hψi⟩ := transfer_feature_difference d R R' hp φ.property j i hj hi
      have h := congrFun heq ⟨ψ,hψ⟩
      change adaptedFeature d ψ i=adaptedFeature d ψ j at h
      rw [hψi,hψj] at h
      norm_num at h

theorem indicatorSpan_eq_of_small_projections (d : ℕ) (R R' : Set (X → D))
    (hsubset : R'⊆R) (hclosed : ∀ φ∈R',∀ ψ∈R',φ⊓ψ∈R')
    (hp : ∀ U : Finset X,U.card≤d+1 → relationProjection U R=relationProjection U R') :
    indicatorSpan d R=indicatorSpan d R' := by
  have hle := adaptedSpan_le_of_small_projections d R R' hclosed (fun U hU => (hp U hU).le)
  have hother : indicatorSpan d R' ≤ indicatorSpan d R :=
    Submodule.span_mono (Set.image_mono hsubset)
  have hother' : adaptedSpan d R'≤adaptedSpan d R := by
    rw [adaptedSpan_eq_map,adaptedSpan_eq_map]
    exact Submodule.map_mono hother
  have heq := le_antisymm hle hother'
  rw [adaptedSpan_eq_map,adaptedSpan_eq_map] at heq
  exact Submodule.map_injective_of_injective (adaptedTransform_injective d) heq

theorem numericalSpan_eq_of_small_projections (d : ℕ) (label : D → ℚ) (R R' : Set (X → D))
    (hsubset : R'⊆R) (hclosed : ∀ φ∈R',∀ ψ∈R',φ⊓ψ∈R')
    (hp : ∀ U : Finset X,U.card≤d+1 → relationProjection U R=relationProjection U R') :
    numericalSpan d label R=numericalSpan d label R' :=
  numericalSpan_eq_of_indicatorSpan_eq d label R R'
    (indicatorSpan_eq_of_small_projections d R R' hsubset hclosed hp)

theorem indicator_zero_eq (φ ψ : X → D) : indicator 0 φ=indicator 0 ψ := by
  funext S
  change (Pi.single (fun x : S.val => φ x.val) (1 : ℚ) : (S.val → D) → ℚ)=
    Pi.single (fun x : S.val => ψ x.val) 1
  apply congrArg (fun a : S.val → D => (Pi.single a (1 : ℚ) : (S.val → D) → ℚ))
  funext x
  have hS : S.val=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero S.property)
  exact False.elim (Finset.notMem_empty x.val (hS ▸ x.property))

theorem indicatorSpan_zero_eq_of_nonempty_iff (R R' : Set (X → D))
    (hne : R.Nonempty ↔ R'.Nonempty) : indicatorSpan 0 R=indicatorSpan 0 R' := by
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨φ,hφ,rfl⟩
    obtain ⟨ψ,hψ⟩ := hne.mp ⟨φ,hφ⟩
    exact ⟨ψ,hψ,indicator_zero_eq ψ φ⟩
  · rintro ⟨ψ,hψ,rfl⟩
    obtain ⟨φ,hφ⟩ := hne.mpr ⟨ψ,hψ⟩
    exact ⟨φ,hφ,indicator_zero_eq φ ψ⟩

theorem numericalSpan_zero_eq_of_nonempty_iff (label : D → ℚ) (R R' : Set (X → D))
    (hne : R.Nonempty ↔ R'.Nonempty) : numericalSpan 0 label R=numericalSpan 0 label R' :=
  numericalSpan_eq_of_indicatorSpan_eq 0 label R R' (indicatorSpan_zero_eq_of_nonempty_iff R R' hne)

end ImpDichotomy.Reconstruction.Semilattice
