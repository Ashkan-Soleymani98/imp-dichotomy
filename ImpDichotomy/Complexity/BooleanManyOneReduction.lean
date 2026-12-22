import ImpDichotomy.Complexity.BooleanBlockCorrectness
import ImpDichotomy.Complexity.BooleanLiftPPReduction
import ImpDichotomy.Algorithm.NumberedConstants

/-!
# Actual Boolean-to-singleton-CSP reductions from no Taylor operation

The complete column-block parser/validator/program/writer is certified on
binary words, then composed with the actual pp and equality-elimination
machines. Every fixed finite Boolean source language reduces to the full
singleton expansion of any non-Taylor language. This still requires the
independent NP-complete Boolean source proof before asserting NP-hardness.
-/

namespace ImpDichotomy.Complexity.BooleanInterpretationBinary

open Turing Computability MachineComposition Algebra Reduction Reduction.BooleanInterpretation

variable {D : Type} [Fintype D] {C : OperationClone D} {K : ℕ}

noncomputable def candidate (Δ : Language (Fin 2)) (bits : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode
    (BooleanBlockMachine.transform (BooleanBlockMachine.recipe (D := D) Δ) (dimension D)
      (BooleanBlockMachine.columns (D := D) Δ)
      ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], []))))

noncomputable def candidateComputableInPolyTime (Δ : Language (Fin 2)) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (candidate (D := D) Δ) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have ht := MachineComposition.comp hd
    (BooleanBlockMachine.computableInPolyTime (BooleanBlockMachine.recipe (D := D) Δ) (dimension D)
      (BooleanBlockMachine.columns (D := D) Δ))
  exact MachineComposition.comp ht UnboundedEncoderMachine.computableInPolyTime

noncomputable def map (Δ : Language (Fin 2)) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck Δ 0 bits then candidate (D := D) Δ bits else []

noncomputable def computableInPolyTime (Δ : Language (Fin 2)) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map (D := D) Δ) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Δ 0)
    (candidateComputableInPolyTime (D := D) Δ)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding [])

theorem map_on_input (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2)) (q : Input Δ 0) :
    map (D := D) Δ ((BinaryInput.inputCodec Δ 0).encode q) =
      (BinaryInput.inputCodec (language W Δ) 0).encode (input W Δ q) := by
  rw [map, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase Δ 0 q]
  simp only [candidate, PrefixCodec.decode_encode, Option.getD_some]
  rw [BooleanBlockMachine.transform_erased W, ← BinaryInput.Unbounded.input_encode_erase]

theorem map_on_malformed (Δ : Language (Fin 2)) (bits : Bits)
    (h : (BinaryInput.inputCodec Δ 0).decode bits = none) : map (D := D) Δ bits = [] := by
  rw [map, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem correct (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2)) (bits : Bits) :
    bits ∈ CSPBinary.satisfiabilityLanguage Δ ↔
      map (D := D) Δ bits ∈ CSPBinary.satisfiabilityLanguage (language W Δ) := by
  cases hq : (BinaryInput.inputCodec Δ 0).decode bits with
  | none =>
    rw [map_on_malformed Δ bits hq]
    have hempty : (BinaryInput.inputCodec (language W Δ) 0).decode [] = none := rfl
    simp only [CSPBinary.satisfiabilityLanguage, Set.mem_setOf_eq, hq, hempty,
      reduceCtorEq, false_and, exists_false]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff Δ 0 bits q).mp hq
    rw [heq, CSPBinary.encode_mem_satisfiabilityLanguage, map_on_input W,
      CSPBinary.encode_mem_satisfiabilityLanguage]
    exact (input_satisfiable_iff W Δ q).symm

noncomputable def reduction (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2)) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ) (CSPBinary.satisfiabilityLanguage (language W Δ)) where
  map := map (D := D) Δ
  time := ⟨computableInPolyTime (D := D) Δ⟩
  correct := correct W Δ

theorem exists_nonTaylor_singleton_reduction (Γ : Language D) (hnot : ¬HasTaylor Γ)
    (Δ : Language (Fin 2)) :
    Nonempty (ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ)
      (CSPBinary.satisfiabilityLanguage (partialSingletonExpansion Γ Finset.univ))) := by
  obtain ⟨W, ⟨r⟩⟩ := BooleanLiftPPReduction.exists_lifted_language_reduction Γ hnot Δ
  exact ⟨(reduction W Δ).trans r⟩

theorem exists_nonTaylor_numbered_reduction {k : ℕ} (Γ : Language D)
    (enumeration : D ≃ Fin k) (hnot : ¬HasTaylor Γ) (Δ : Language (Fin 2)) :
    Nonempty (ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ)
      (CSPBinary.satisfiabilityLanguage (Algorithm.NumberedConstants.language Γ enumeration.symm))) := by
  classical
  let Λ := Algorithm.NumberedConstants.language Γ enumeration.symm
  have hid : ∀ a (f : (Fin a → D) → D), Preserves Λ f → IsIdempotent f := by
    intro a f hf x
    have hfix := ((Algorithm.NumberedConstants.preserves_language_iff Γ enumeration.symm f).mp hf).2
    simpa only [Equiv.symm_apply_apply] using hfix (enumeration x)
  have hnotΛ : ¬HasTaylor Λ :=
    fun h => hnot ((Algorithm.NumberedConstants.hasTaylor_language_iff Γ enumeration.symm).mp h)
  obtain ⟨W, _, _⟩ := exists_boolean_pp_obstruction Λ hid hnotΛ (BooleanLiftPPReduction.sourceBound Δ)
  obtain ⟨r⟩ := PPSubstitutionBinary.exists_reduction_of_ppDefinable (Γ := Λ) (Δ := language W Δ) (by
    apply ppDefinable_language
    intro s
    have hs := BooleanLiftPPReduction.sourceTable_card_le Δ s
    omega)
  exact ⟨(reduction W Δ).trans r⟩

end ImpDichotomy.Complexity.BooleanInterpretationBinary
