import ImpDichotomy.Complexity.MaintainedPrimeRefreshCorrectness
import ImpDichotomy.Complexity.FiniteFieldOutputWidths

/-! # All-raw retained matrix growth and refreshed chart widths -/

namespace ImpDichotomy.Complexity.MaintainedPrimeRefreshMachine

open Computability FiniteFieldRowMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem currentChart_widths (state : State p) :
    (currentChart p state).1.length=state.1.length ∧ (currentChart p state).2.length≤state.1.length ∧
      ∀word∈(currentChart p state).2,word.length=state.1.length := by
  obtain ⟨hp,hb,hw⟩ := FiniteFieldBasisMachine.output_widths state
  refine ⟨?_,?_,?_⟩
  · simpa only [currentChart,encodeAffine,encodeWord,CurrentPrimeLearningStepMachine.current,List.length_map] using hp
  · simpa only [currentChart,encodeAffine,CurrentPrimeLearningStepMachine.current,List.length_map] using hb
  · intro word hword
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hword
    simpa only [encodeDirection,encodeWord,List.length_map] using hw row hrow

theorem refreshed_point_length (input : State p×Context (D := D)) :
    (MaintainedPrimeLearningMachine.affine p (refresh p input)).1.length=input.1.1.length := by
  simp only [MaintainedPrimeLearningMachine.affine,selected_refresh,MaintainedPrimeLearningMachine.decodeWord,List.length_map]
  exact (currentChart_widths p input.1).1

theorem next_state_encoded_length (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : State p×Context (D := D)) :
    ((AffineEquationStepMachine.stateEncoding (F := ZMod p)).encode (run p w hm alphabet solve input).2.2.1).length=
      ((AffineEquationStepMachine.stateEncoding (F := ZMod p)).encode input.1).length+2*input.1.1.length+3 := by
  change ((AffineEquationStepMachine.stateEncoding (F := ZMod p)).encode
    (AffineEquationStepMachine.nextState (input.1,MaintainedPrimeLearningMachine.transportInput p w hm alphabet solve (refresh p input)))).length=_
  rw [AffineEquationStepMachine.nextState_encoded_length]
  change _+2*(MaintainedPrimeLearningMachine.affine p (refresh p input)).1.length+3=_
  rw [refreshed_point_length]

theorem next_state_columns (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : State p×Context (D := D)) :
    (run p w hm alphabet solve input).2.2.1.1=input.1.1 := rfl

noncomputable def scalarWordBound : ℕ := Finset.univ.sup (fun a : ZMod p=>(finEncodingNatBool.encode a.val).length)

theorem encodeWord_length_le (word : List (ZMod p)) :
    (UnboundedParserMachine.natListEncoding.encode (encodeWord p word)).length≤word.length*(scalarWordBound p+1) := by
  apply FoldMachine.encodeList_map_length_le
  intro a ha
  exact Finset.le_sup (f := fun a : ZMod p=>(finEncodingNatBool.encode a.val).length) (Finset.mem_univ a)

noncomputable def chartBudget (N : ℕ) : ℕ := N*(scalarWordBound p+1)+N*(N*(scalarWordBound p+1)+1)+1

theorem currentChart_encoded_length_le (state : State p) :
    (MaintainedLinearChartMachine.chartEncoding.encode (currentChart p state)).length≤chartBudget p state.1.length := by
  obtain ⟨hp,hb,hw⟩ := FiniteFieldBasisMachine.output_widths state
  have hpoint := encodeWord_length_le p (FiniteFieldBasisMachine.output state).1.2
  rw [hp] at hpoint
  have hdirs := FoldMachine.encodeList_map_length_le UnboundedParserMachine.natListEncoding (encodeDirection p)
    (FiniteFieldBasisMachine.output state).2 (state.1.length*(scalarWordBound p+1)) (by
      intro row hrow
      have h := encodeWord_length_le p row.2
      rw [hw row hrow] at h
      exact h)
  have hmul := Nat.mul_le_mul_right (state.1.length*(scalarWordBound p+1)+1) hb
  have hdirsBound := hdirs.trans hmul
  rw [MaintainedLinearChartMachine.chartEncoding,ProductMachine.encoding_length]
  change (UnboundedParserMachine.natListEncoding.encode (encodeWord p (FiniteFieldBasisMachine.output state).1.2)).length+
    (FoldMachine.encodeList UnboundedParserMachine.natListEncoding ((FiniteFieldBasisMachine.output state).2.map (encodeDirection p))).length+1≤_
  dsimp only [chartBudget]
  omega

end ImpDichotomy.Complexity.MaintainedPrimeRefreshMachine
