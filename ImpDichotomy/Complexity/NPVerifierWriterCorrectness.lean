import ImpDichotomy.Complexity.NPVerifierProtocolWriterCorrectness

/-! # The actual binary tableau writer produces exactly the proved CSP -/

namespace ImpDichotomy.Complexity.NPVerifierTableau.Writer

open Turing Computability MachineComposition FixedNatExpressionMachine RawRecipes
open scoped Classical

variable {verify : Bits × Bits → Bool}

theorem constraints_eq_erase (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    constraints q ht x = eraseNumbered ht.tm (height q ht x.length) (microClock q ht x.length)
      (verifierInstance q ht x) := by
  simp only [constraints,oneDimensional,twoDimensional,adjacency,emit,
    IndexedRecipeMachine.indexed_eq_range,IndexedRecipeMachine.grid_eq_ranges,
    numericContext_eq,marker,PolynomialMarkerMachine.markers_on_word_length,List.length_tail,
    Polynomial.eval_add,Polynomial.eval_one,← microClock_eq_eval,← height_eq_eval]
  unfold verifierInstance TableauCSP.constrainedInstance TableauCSP.structuralInstance
  simp only [eraseNumbered_append]
  rw [control_family_exact ht.tm x (q.eval x.length),column_grid_exact ht.tm x (q.eval x.length),
    state_family_exact ht.tm x (q.eval x.length),cell_grid_exact ht.tm x (q.eval x.length),
    boundary_family_exact ht.tm x (q.eval x.length),initial_atom_exact ht x (q.eval x.length),
    allowed_family_exact ht x (q.eval x.length),adjacent_family_exact ht x (q.eval x.length),
    accepting_atom_exact ht x (q.eval x.length)]
  simp only [List.append_assoc]

theorem declarations_eq (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    marker (variablePolynomial q ht) x = declarations (height q ht x.length) (microClock q ht x.length) := by
  apply List.eq_replicate_iff.mpr
  constructor
  · rw [marker,PolynomialMarkerMachine.markers_on_word_length]
    simp [variablePolynomial,declarations,← microClock_eq_eval,← height_eq_eval]
  · intro u _
    exact Subsingleton.elim _ _

theorem raw_eq_erase (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    raw q ht x = BinaryInput.Unbounded.eraseInput (numberedInput q ht x) := by
  apply Prod.ext
  · exact declarations_eq q ht x
  · apply Prod.ext
    · exact constraints_eq_erase q ht x
    · rfl

theorem map_eq_encodedCSP (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    map q ht x = encodedCSP q ht x := by
  rw [map,raw_eq_erase,← encodedCSP_raw]

theorem decode_map (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    (BinaryInput.inputCodec (TableauCSP.language ht.tm) 0).decode (map q ht x) =
      some (numberedInput q ht x) := by
  rw [map_eq_encodedCSP,encodedCSP,BinaryInput.input_decode_encode]

theorem raw_valid (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    BinaryInput.Unbounded.Valid (TableauCSP.language ht.tm) 0 (raw q ht x) := by
  rw [raw_eq_erase]
  exact BinaryInput.Unbounded.valid_erase _ _ _

theorem correct (q : Polynomial ℕ)
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    map q ht x ∈ CSPBinary.satisfiabilityLanguage (TableauCSP.language ht.tm) ↔
      ∃ certificate : Bits, certificate.length ≤ q.eval x.length ∧ verify (x,certificate) = true := by
  rw [map_eq_encodedCSP,encodedCSP_correct]

end ImpDichotomy.Complexity.NPVerifierTableau.Writer
