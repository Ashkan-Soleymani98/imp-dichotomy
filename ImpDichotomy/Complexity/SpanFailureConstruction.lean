import ImpDichotomy.Complexity.PinRemovalCorrectness
import ImpDichotomy.Complexity.SyntaxPresentation
import ImpDichotomy.Complexity.IdealMembershipComplexity

/-!
# Span failure supplies the actual encoded pin-removal program

The separating polynomial and recovery map are obtained from the checked
span-failure theorem. Its exact sparse presentation is fixed preprocessing.
The resulting program has an actual polynomial binary-time certificate;
there is no supplied query, presentation, correction map or runtime premise.
This is the computational construction in Proposition 5.6. The hard-source
classification and total single-bit-language reduction remain separate.
-/

namespace ImpDichotomy.Complexity.PinRemovalMachine

open Reduction

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

theorem not_spanCondition_gives_encoded_construction (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hspan : ¬SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (G : SparsePolynomial D d),
      ¬Covered Γ e ∧
      PolynomialTime (ProductMachine.encoding bitsEncoding (NumberedPinMachine.pinsEncoding (D := D)))
        bitsEncoding (transformEncoded Γ enumeration G) ∧
      ∀ (s : ℕ) (q : Input Γ s) (pins : List (Fin q.declarations.length × D)),
        (∀ x a, (x, a) ∈ pins → a ∈ Set.range e.val) →
          (NumberedPinRemoval.input enumeration q pins G).polynomial.toMvPolynomial.totalDegree ≤ d ∧
          (¬PinListSatisfiable q.instance pins ↔
            transformEncoded Γ enumeration G ((BinaryInput.inputCodec Γ s).encode q,
              pins.map (fun pin => (pin.1.val, pin.2))) ∈ BinaryInput.membershipLanguage Γ d label) := by
  obtain ⟨e, g, hnotcovered, hdegree, hidentity, hrecovery⟩ :=
    not_spanCondition_gives_pinRecovery_data Γ d label hspan
  obtain ⟨G, hG⟩ := exists_sparse_presentation g hdegree
  refine ⟨e, G, hnotcovered, ⟨encodedComputableInPolyTime Γ enumeration G⟩, ?_⟩
  intro s q pins hpins
  refine ⟨SparsePolynomial.totalDegree_toMvPolynomial_le _, ?_⟩
  apply unsatisfiable_iff_encodedMembership enumeration q pins G label e hpins
  · simpa only [hG] using hidentity
  · intro h hh
    exact hrecovery h (by simpa only [hG] using hh)

theorem not_spanCondition_gives_generated_encoded_construction [Nonempty D]
    (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hl : Function.Injective label) (hspan : ¬SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (G : SparsePolynomial D d),
      ¬Covered Γ e ∧
      PolynomialTime (ProductMachine.encoding bitsEncoding (NumberedPinMachine.pinsEncoding (D := D)))
        bitsEncoding (transformEncoded Γ enumeration G) ∧
      ∀ (s : ℕ) (q : Input Γ s) (pins : List (Fin q.declarations.length × D)),
        (∀ x a, (x, a) ∈ pins → a ∈ Set.range e.val) →
          (NumberedPinRemoval.input enumeration q pins G).polynomial.toMvPolynomial.totalDegree ≤ d ∧
          (¬PinListSatisfiable q.instance pins ↔
            transformEncoded Γ enumeration G ((BinaryInput.inputCodec Γ s).encode q,
              pins.map (fun pin => (pin.1.val, pin.2))) ∈ BinaryInput.generatedMembershipLanguage Γ d label) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hl]
  exact not_spanCondition_gives_encoded_construction Γ d enumeration label hspan

end ImpDichotomy.Complexity.PinRemovalMachine
