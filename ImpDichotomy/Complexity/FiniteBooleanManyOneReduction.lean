import ImpDichotomy.Complexity.FiniteBooleanBlockCorrectness
import ImpDichotomy.Complexity.BooleanManyOneReduction

/-! # Genuine binary reductions from any fixed finite CSP to a Boolean CSP

The complete parser, validation, column-block transformation and binary
writer are actual polynomial-time TM2 programs. Malformed inputs map to
the malformed empty word. There is no solver or runtime premise.
-/

namespace ImpDichotomy.Complexity.FiniteBooleanBinary

open Turing Computability MachineComposition Reduction Reduction.FiniteBooleanCoding

variable {E : Type} [Fintype E] {k : ℕ}

noncomputable def candidate (Γ : Language E) (k : ℕ) (bits : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode
    (BooleanBlockMachine.transform (FiniteBooleanBlockMachine.recipe (k := k) Γ) k
      (FiniteBooleanBlockMachine.columns (k := k) Γ)
      ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], []))))

noncomputable def candidateComputableInPolyTime (Γ : Language E) (k : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (candidate Γ k) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have ht := MachineComposition.comp hd
    (BooleanBlockMachine.computableInPolyTime (FiniteBooleanBlockMachine.recipe (k := k) Γ) k
      (FiniteBooleanBlockMachine.columns (k := k) Γ))
  exact MachineComposition.comp ht UnboundedEncoderMachine.computableInPolyTime

noncomputable def map (Γ : Language E) (k : ℕ) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck Γ 0 bits then candidate Γ k bits else []

noncomputable def computableInPolyTime (Γ : Language E) (k : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ k) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ 0)
    (candidateComputableInPolyTime Γ k)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding [])

theorem map_on_input (Γ : Language E) (enumeration : E ≃ Fin k) (q : Input Γ 0) :
    map Γ k ((BinaryInput.inputCodec Γ 0).encode q) =
      (BinaryInput.inputCodec (language Γ enumeration) 0).encode (input Γ enumeration q) := by
  rw [map, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase Γ 0 q]
  simp only [candidate, PrefixCodec.decode_encode, Option.getD_some]
  rw [FiniteBooleanBlockMachine.transform_erased Γ enumeration, ← BinaryInput.Unbounded.input_encode_erase]

omit [Fintype E] in
theorem map_on_malformed (Γ : Language E) (k : ℕ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ 0).decode bits = none) : map Γ k bits = [] := by
  rw [map, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem correct (Γ : Language E) (enumeration : E ≃ Fin k) (bits : Bits) :
    bits ∈ CSPBinary.satisfiabilityLanguage Γ ↔
      map Γ k bits ∈ CSPBinary.satisfiabilityLanguage (language Γ enumeration) := by
  cases hq : (BinaryInput.inputCodec Γ 0).decode bits with
  | none =>
    rw [map_on_malformed Γ k bits hq]
    have hempty : (BinaryInput.inputCodec (language Γ enumeration) 0).decode [] = none := rfl
    simp only [CSPBinary.satisfiabilityLanguage, Set.mem_setOf_eq, hq, hempty,
      reduceCtorEq, false_and, exists_false]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff Γ 0 bits q).mp hq
    rw [heq, CSPBinary.encode_mem_satisfiabilityLanguage, map_on_input Γ enumeration,
      CSPBinary.encode_mem_satisfiabilityLanguage]
    exact (input_satisfiable_iff Γ enumeration q).symm

noncomputable def reduction (Γ : Language E) (enumeration : E ≃ Fin k) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage Γ)
      (CSPBinary.satisfiabilityLanguage (language Γ enumeration)) where
  map := map Γ k
  time := ⟨computableInPolyTime Γ k⟩
  correct := correct Γ enumeration

theorem output_declarations (Γ : Language E) (enumeration : E ≃ Fin k) (q : Input Γ 0) :
    (input Γ enumeration q).declarations.length = q.declarations.length * k :=
  BooleanBlockMachine.declarations_length k q.declarations

theorem output_constraints (Γ : Language E) (enumeration : E ≃ Fin k) (q : Input Γ 0) :
    (input Γ enumeration q).constraints.length = q.constraints.length + q.declarations.length := by
  simp [input, Instance.renameVariables, liftInstance, Input.instance]

end ImpDichotomy.Complexity.FiniteBooleanBinary
