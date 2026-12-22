import ImpDichotomy.Complexity.SpanConditionPolynomialTime
import ImpDichotomy.Complexity.EvaluationPruningCorrectness
import ImpDichotomy.Reconstruction.TaylorCoverSpan

/-! # Original solution spans from fixed Taylor-subdomain point families -/

namespace ImpDichotomy.Complexity.TaylorSubdomainPointFamily

open Algorithm Reconstruction

variable {D : Type} [Fintype D] {Γ : Language D} {n d : ℕ}

abbrev Good (Γ : Language D) := SpanConditionMachine.GoodSubdomain Γ

noncomputable def assignments [Fintype (Good Γ)]
    (selected : (A : Good Γ) → List (Fin n → A.val)) : List (Fin n → D) :=
  (Finset.univ : Finset (Good Γ)).toList.flatMap (fun A =>
    (selected A).map (fun φ x => (φ x).val))

theorem mem_assignments_iff [Fintype (Good Γ)] (selected : (A : Good Γ) → List (Fin n → A.val)) (φ : Fin n → D) :
    φ ∈ assignments selected ↔ ∃ A : Good Γ, ∃ ψ ∈ selected A, (fun x => (ψ x).val) = φ := by
  classical
  simp [assignments]

theorem assignments_sound [Fintype (Good Γ)] (q : Input Γ d)
    (selected : (A : Good Γ) → List (Fin q.declarations.length → A.val))
    (hsource : ∀ A, ∀ φ ∈ selected A, φ ∈ (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions) :
    ∀ φ ∈ assignments selected, φ ∈ q.instance.Solutions := by
  intro φ hφ
  obtain ⟨A, ψ, hψ, rfl⟩ := (mem_assignments_iff selected φ).mp hφ
  exact (TaylorSubdomainBinary.restrictInput_solutions A.val q ψ).mp (hsource A ψ hψ)

theorem assignments_span [Fintype (Good Γ)] (label : D → ℚ) (hspan : SpanCondition Γ d label) (q : Input Γ d)
    (selected : (A : Good Γ) → List (Fin q.declarations.length → A.val))
    (hsource : ∀ A, ∀ φ ∈ selected A, φ ∈ (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions)
    (hspaces : ∀ A, numericalSpan d (fun a : A.val => label a.val) {φ | φ ∈ selected A} =
      numericalSpan d (fun a : A.val => label a.val) (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions) :
    numericalSpan d label {φ | φ ∈ assignments selected} = numericalSpan d label q.instance.Solutions := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨φ,hφ,rfl⟩
    exact Submodule.subset_span ⟨φ, assignments_sound q selected hsource φ hφ, rfl⟩
  · rw [numericalSpan_eq_iSup_taylorSubdomains d label hspan q.instance]
    apply iSup_le
    intro A
    apply iSup_le
    intro hA
    let good : Good Γ := ⟨A,hA⟩
    have hle : numericalSpan d (fun a : A => label a.val) {φ | φ ∈ selected good} ≤
        numericalSpan d label {φ | φ ∈ assignments selected} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨φ,hφ,rfl⟩
      exact Submodule.subset_span ⟨fun x => (φ x).val,
        (mem_assignments_iff selected _).mpr ⟨good,φ,hφ,rfl⟩,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,hφ,rfl⟩
    let ψ : Fin q.declarations.length → A := fun x => ⟨φ x,hφ.2 x⟩
    have hψ : ψ ∈ (TaylorSubdomainBinary.restrictInput A q).instance.Solutions :=
      (TaylorSubdomainBinary.restrictInput_solutions A q ψ).mpr hφ.1
    have hv : evaluationVector d (fun a : A => label a.val) ψ ∈
        numericalSpan d (fun a : A => label a.val) {φ | φ ∈ selected good} := by
      rw [hspaces good]
      exact Submodule.subset_span ⟨ψ,hψ,rfl⟩
    exact hle hv

end ImpDichotomy.Complexity.TaylorSubdomainPointFamily
