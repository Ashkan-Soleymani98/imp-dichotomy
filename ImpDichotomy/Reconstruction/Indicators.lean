import ImpDichotomy.SpanCriterion
import ImpDichotomy.Reconstruction.Absorption

/-!
# Indicator blocks and multilinear extensions

The extension is constructed from products of coordinate functionals. Thus its
multilinearity is part of its type, rather than an informal property of a sum.
-/

namespace ImpDichotomy.Reconstruction

open scoped BigOperators

section Extension

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- The multilinear extension of an operation specified on a finite basis. -/
noncomputable def operationExtension (t : (I → A) → A) :
    MultilinearMap ℚ (fun _ : I => A → ℚ) (A → ℚ) := by
  classical
  exact ∑ a : I → A,
    ((MultilinearMap.mkPiAlgebra ℚ I ℚ).compLinearMap
      (fun i => LinearMap.proj (a i))).smulRight (Pi.single (t a) 1)

theorem operationExtension_apply (t : (I → A) → A) (v : I → A → ℚ) :
    operationExtension t v =
      ∑ a : I → A, (∏ i : I, v i (a i)) •
        (Pi.single (t a) (1 : ℚ) : A → ℚ) := by
  classical
  simp [operationExtension, MultilinearMap.sum_apply,
    MultilinearMap.compLinearMap_apply]

/-- The extension agrees with its defining operation on standard basis vectors. -/
theorem operationExtension_basis (t : (I → A) → A) (a : I → A) :
    operationExtension t (fun i => Pi.single (a i) (1 : ℚ)) =
      (Pi.single (t a) (1 : ℚ) : A → ℚ) := by
  classical
  rw [operationExtension_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    have hne : ∃ i, b i ≠ a i := by
      exact not_forall.mp (fun h => hba (funext h))
    obtain ⟨i, hi⟩ := hne
    have hz : (∏ j : I, (Pi.single (a j) (1 : ℚ) : A → ℚ) (b j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hz, zero_smul]
  · simp

end Extension

section IndicatorBlocks

variable {X D I : Type} [Fintype X] [Fintype D] [Fintype I]

abbrev SmallSupport (X : Type) (d : ℕ) := {S : Finset X // S.card ≤ d}

noncomputable instance smallSupportFintype (X : Type) [Fintype X] (d : ℕ) :
    Fintype (SmallSupport X d) := Fintype.ofFinite _

abbrev IndicatorBlock (D : Type) {X : Type} {d : ℕ} (S : SmallSupport X d) :=
  (S.val → D) → ℚ

abbrev IndicatorSpace (X D : Type) (d : ℕ) :=
  (S : SmallSupport X d) → IndicatorBlock D S

noncomputable def indicator (d : ℕ) (φ : X → D) : IndicatorSpace X D d := by
  classical
  exact fun S => Pi.single (fun x : S.val => φ x.val) 1

noncomputable def indicatorSpan (d : ℕ) (R : Set (X → D)) :
    Submodule ℚ (IndicatorSpace X D d) :=
  Submodule.span ℚ (indicator d '' R)

def coordinatewise (t : (I → D) → D) (φ : I → X → D) : X → D :=
  fun x => t (fun i => φ i x)

def PreservesRelation (t : (I → D) → D) (R : Set (X → D)) : Prop :=
  ∀ φ : I → X → D, (∀ i, φ i ∈ R) → coordinatewise t φ ∈ R

noncomputable def blockwiseExtension (d : ℕ) (t : (I → D) → D) :
    MultilinearMap ℚ (fun _ : I => IndicatorSpace X D d) (IndicatorSpace X D d) := by
  classical
  exact MultilinearMap.pi (fun S : SmallSupport X d =>
    (operationExtension (fun a : I → S.val → D =>
      fun x : S.val => t (fun i => a i x))).compLinearMap
        (fun _ => LinearMap.proj S))

omit [Fintype X] in
/-- Lemma 3.1 on actual assignments. -/
theorem blockwiseExtension_indicator (d : ℕ) (t : (I → D) → D)
    (φ : I → X → D) :
    blockwiseExtension d t (fun i => indicator d (φ i)) =
      indicator d (coordinatewise t φ) := by
  classical
  funext S
  exact operationExtension_basis _ (fun i => fun x : S.val => φ i x.val)

omit [Fintype X] [Fintype D] in
theorem indicatorSpan_eq_span_range (d : ℕ) (R : Set (X → D)) :
    indicatorSpan d R = Submodule.span ℚ
      (Set.range (fun φ : R => indicator d φ.val)) := by
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ, hφ⟩, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.val, φ.property, rfl⟩

/-- Lemma 3.1 on rational spans: closure follows from actual multilinearity. -/
theorem indicatorSpan_closed (d : ℕ) (t : (I → D) → D)
    (R : Set (X → D)) (hpres : PreservesRelation t R) :
    ClosedUnder (blockwiseExtension d t) (indicatorSpan d R) := by
  classical
  letI : Fintype R := Fintype.ofFinite _
  intro v hv
  have hw : ∀ i : I, ∃ w : R → ℚ,
      (∑ φ : R, w φ • indicator d φ.val) = v i := by
    intro i
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      ((indicatorSpan_eq_span_range d R) ▸ hv i)
  choose w hw using hw
  have heq : v = (fun i => ∑ φ : R, w i φ • indicator d φ.val) :=
    funext (fun i => (hw i).symm)
  rw [heq, MultilinearMap.map_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [MultilinearMap.map_smul_univ, blockwiseExtension_indicator]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨coordinatewise t (fun i => (a i).val),
    hpres _ (fun i => (a i).property), rfl⟩

omit [Fintype X] [Fintype D] in
theorem polymorphism_preserves_solutions (Γ : Language D) {p : ℕ}
    (t : (Fin p → D) → D) (ht : Preserves Γ t) (P : Instance Γ X) :
    PreservesRelation t P.Solutions := by
  intro φ hφ c hc
  exact ht c.symbol (fun i => φ i ∘ c.scope) (fun i => hφ i c hc)

end IndicatorBlocks

end ImpDichotomy.Reconstruction
