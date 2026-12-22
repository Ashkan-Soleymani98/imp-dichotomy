import ImpDichotomy.FiniteGridIdeal
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Artinian.Ring

/-! # The finite-dimensional coordinate algebra of a CSP instance

Evaluation at the actual finite solution set has exactly the original
constraint-generated ideal as its kernel. Its quotient therefore embeds
in a finite product of rational fields. This proves the zero-dimensional
claim from Section 2.1, including the unit ideal as the trivial quotient.
-/

namespace ImpDichotomy

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty D] {Γ : Language D}

noncomputable def Instance.solutionEvaluationHom (P : Instance Γ X) (label : D → ℚ) :
    MvPolynomial X ℚ →ₐ[ℚ] (P.Solutions → ℚ) :=
  Pi.algHom ℚ (fun _ : P.Solutions => ℚ)
    (fun φ => MvPolynomial.aeval (label ∘ φ.val))

theorem Instance.solutionEvaluationHom_ker (P : Instance Γ X) (label : D → ℚ)
    (hinj : Function.Injective label) :
    RingHom.ker (P.solutionEvaluationHom label).toRingHom=P.generatedIdeal label := by
  ext f
  rw [RingHom.mem_ker,mem_generatedIdeal_iff P label hinj]
  constructor
  · intro h φ hφ
    exact congrFun h ⟨φ,hφ⟩
  · intro h
    funext φ
    exact h φ.val φ.property

theorem Instance.generatedIdeal_quotient_finiteDimensional (P : Instance Γ X) (label : D → ℚ)
    (hinj : Function.Injective label) :
    FiniteDimensional ℚ (MvPolynomial X ℚ ⧸ P.generatedIdeal label) := by
  classical
  let ev := P.solutionEvaluationHom label
  letI : Fintype P.Solutions := Fintype.ofFinite _
  letI : FiniteDimensional ℚ ev.range :=
    FiniteDimensional.of_injective ev.range.val.toLinearMap Subtype.val_injective
  let e : (MvPolynomial X ℚ ⧸ P.generatedIdeal label) ≃ₐ[ℚ] ev.range :=
    (Ideal.quotientEquivAlgOfEq ℚ (P.solutionEvaluationHom_ker label hinj).symm).trans
      (Ideal.quotientKerEquivRange ev)
  exact e.toLinearEquiv.symm.finiteDimensional

theorem Instance.generatedIdeal_quotient_isArtinian (P : Instance Γ X) (label : D → ℚ)
    (hinj : Function.Injective label) :
    IsArtinianRing (MvPolynomial X ℚ ⧸ P.generatedIdeal label) := by
  letI := P.generatedIdeal_quotient_finiteDimensional label hinj
  exact IsArtinianRing.of_finite ℚ (MvPolynomial X ℚ ⧸ P.generatedIdeal label)

theorem Instance.generatedIdeal_quotient_krullDimLE_zero (P : Instance Γ X) (label : D → ℚ)
    (hinj : Function.Injective label) :
    Ring.KrullDimLE 0 (MvPolynomial X ℚ ⧸ P.generatedIdeal label) := by
  letI := P.generatedIdeal_quotient_isArtinian label hinj
  infer_instance

theorem Instance.generatedIdeal_quotient_krullDim_eq_zero (P : Instance Γ X) (label : D → ℚ)
    (hinj : Function.Injective label) (hproper : P.generatedIdeal label≠⊤) :
    ringKrullDim (MvPolynomial X ℚ ⧸ P.generatedIdeal label)=0 := by
  letI : Nontrivial (MvPolynomial X ℚ ⧸ P.generatedIdeal label) :=
    Ideal.Quotient.nontrivial hproper
  exact (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp
    (P.generatedIdeal_quotient_krullDimLE_zero label hinj)

end ImpDichotomy
