import ImpDichotomy.Complexity.CoreBitLanguage
import ImpDichotomy.Complexity.SingletonManyOneReduction
import ImpDichotomy.Complexity.MachineClosure
import ImpDichotomy.Reduction.SelectedImageCore

/-!
# Span failure reduces a concrete non-Taylor core CSP to ideal membership

The selected value family enumerates exactly the image of the produced
endomorphism. Its singleton expansion retracts onto an actual nonempty
non-Taylor induced core. Identity-machine core equivalence and the actual
total singleton reduction give the complete binary many-one map. Proving
the general non-Taylor-core CSP NP-hardness theorem is still separate.
-/

namespace ImpDichotomy.Complexity

open Algorithm.NumberedConstants Reduction

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

theorem spanFailure_reduces_nonTaylor_core (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hspan : ¬SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (b : ℕ) (values : Fin b → D) (A : Finset D),
      ¬Covered Γ e ∧ Set.range values = Set.range e.val ∧ A.Nonempty ∧
      IsCore ((language Γ values).induced A) ∧ ¬HasTaylor ((language Γ values).induced A) ∧
      Nonempty (ManyOneReduction (CSPBinary.unsatisfiabilityLanguage ((language Γ values).induced A))
        (BinaryInput.membershipLanguage Γ d label)) := by
  classical
  let default : D := Classical.choice (inferInstance : Nonempty D)
  obtain ⟨e, hnotcovered, hmaps⟩ := SingletonReductionMachine.not_spanCondition_gives_manyOne
    Γ d enumeration default label hspan
  letI : Fintype (Set.range e.val) := Fintype.ofFinite _
  let b := Fintype.card (Set.range e.val)
  let code := Fintype.equivFin (Set.range e.val)
  let values : Fin b → D := fun i => (code.symm i).val
  have hvalues : ∀ i, values i ∈ Set.range e.val := fun i => (code.symm i).property
  have hrange : Set.range values = Set.range e.val := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact hvalues i
    · intro ha
      refine ⟨code ⟨a, ha⟩, ?_⟩
      simp only [values, Equiv.symm_apply_apply]
  have hcover : Set.range e.val ⊆ Set.range values := by rw [hrange]
  obtain ⟨A, r, hA, hr, _, _, hcore, hnotTaylor⟩ :=
    SelectedImageCore.exists_nonTaylor_core Γ values e hnotcovered hcover
  obtain ⟨mapPins⟩ := hmaps b values hvalues
  let mapCore : ManyOneReduction (CSPBinary.unsatisfiabilityLanguage ((language Γ values).induced A))
      (CSPBinary.unsatisfiabilityLanguage (language Γ values)) :=
    (CSPCoreBinary.includeReduction A r hr).complement
  exact ⟨e, b, values, A, hnotcovered, hrange, hA, hcore, hnotTaylor, ⟨mapCore.trans mapPins⟩⟩

theorem spanFailure_reduces_nonTaylor_core_generated (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hl : Function.Injective label)
    (hspan : ¬SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (b : ℕ) (values : Fin b → D) (A : Finset D),
      ¬Covered Γ e ∧ Set.range values = Set.range e.val ∧ A.Nonempty ∧
      IsCore ((language Γ values).induced A) ∧ ¬HasTaylor ((language Γ values).induced A) ∧
      Nonempty (ManyOneReduction (CSPBinary.unsatisfiabilityLanguage ((language Γ values).induced A))
        (BinaryInput.generatedMembershipLanguage Γ d label)) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hl]
  exact spanFailure_reduces_nonTaylor_core Γ d enumeration label hspan

end ImpDichotomy.Complexity
