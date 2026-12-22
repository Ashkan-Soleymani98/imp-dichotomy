import ImpDichotomy.Complexity.EqualityTransformCorrectness
import ImpDichotomy.Complexity.MachineInputValidation
import ImpDichotomy.Complexity.MachineUnboundedEncoder
import ImpDichotomy.Complexity.CSPInputLanguage

/-!
# Literal total binary many-one elimination of equality

Source validation selects the actual parser/merge/scope/writer program.
Malformed source words map to the malformed empty word, so both CSP
satisfiability languages exclude them. Every valid source maps to the
canonical encoding of the proved typed equality elimination.
-/

namespace ImpDichotomy.Complexity.EqualityEliminationBinary

open Turing Computability MachineComposition Algorithm.NumberedEqualities Reduction

variable {D : Type} [Fintype D]

def candidate (offset : ℕ) (bits : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode
    (EqualityTransformMachine.transform offset ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], []))))

noncomputable def candidateComputableInPolyTime (offset : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (candidate offset) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have ht := MachineComposition.comp hd (EqualityTransformMachine.computableInPolyTime offset)
  exact MachineComposition.comp ht UnboundedEncoderMachine.computableInPolyTime

noncomputable def map (Γ : Language D) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck (language Γ) 0 bits then candidate Γ.relationCount bits else []

noncomputable def computableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime (language Γ) 0)
    (candidateComputableInPolyTime Γ.relationCount)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding [])

theorem map_on_input (Γ : Language D) (q : Input (language Γ) 0) :
    map Γ ((BinaryInput.inputCodec (language Γ) 0).encode q) =
      (BinaryInput.inputCodec Γ 0).encode (EqualitySource.eliminateInput q) := by
  rw [map, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase (language Γ) 0 q]
  simp only [candidate, PrefixCodec.decode_encode, Option.getD_some]
  rw [EqualityTransformMachine.transform_erased, ← BinaryInput.Unbounded.input_encode_erase]

theorem map_on_malformed (Γ : Language D) (bits : Bits)
    (h : (BinaryInput.inputCodec (language Γ) 0).decode bits = none) : map Γ bits = [] := by
  rw [map, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem correct (Γ : Language D) (bits : Bits) :
    bits ∈ CSPBinary.satisfiabilityLanguage (language Γ) ↔ map Γ bits ∈ CSPBinary.satisfiabilityLanguage Γ := by
  cases hq : (BinaryInput.inputCodec (language Γ) 0).decode bits with
  | none =>
    rw [map_on_malformed Γ bits hq]
    have hempty : (BinaryInput.inputCodec Γ 0).decode [] = none := rfl
    simp only [CSPBinary.satisfiabilityLanguage, Set.mem_setOf_eq, hq, hempty,
      reduceCtorEq, false_and, exists_false]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff (language Γ) 0 bits q).mp hq
    rw [heq, CSPBinary.encode_mem_satisfiabilityLanguage, map_on_input,
      CSPBinary.encode_mem_satisfiabilityLanguage]
    exact (EqualitySource.eliminateInput_satisfiable_iff q).symm

noncomputable def reduction (Γ : Language D) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage (language Γ)) (CSPBinary.satisfiabilityLanguage Γ) where
  map := map Γ
  time := ⟨computableInPolyTime Γ⟩
  correct := correct Γ

theorem valid_output (Γ : Language D) (bits : Bits)
    (h : ((BinaryInput.inputCodec (language Γ) 0).decode bits).isSome = true) :
    ∃ q : Input Γ 0, (BinaryInput.inputCodec Γ 0).decode (map Γ bits) = some q := by
  cases hq : (BinaryInput.inputCodec (language Γ) 0).decode bits with
  | none => simp [hq] at h
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff (language Γ) 0 bits q).mp hq
    refine ⟨EqualitySource.eliminateInput q, ?_⟩
    rw [heq, map_on_input, BinaryInput.input_decode_encode]

end ImpDichotomy.Complexity.EqualityEliminationBinary
