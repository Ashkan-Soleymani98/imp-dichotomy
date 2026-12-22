import ImpDichotomy.Complexity.MachineHomogeneousForward
import ImpDichotomy.Complexity.MachineInputValidation
import ImpDichotomy.Reduction.Homogeneous.RationalBinarySyntax

/-! # An all-bit polynomial-time forward program with exact malformed handling

The genuine source decoder/validator selects the full writer or a fixed
ADD/NZ contradiction. Canonical valid source words produce exactly the
raw writer's canonical binary output. The represented-source target SAT
equivalence remains a separate correctness theorem.
-/

namespace ImpDichotomy.Complexity.HomogeneousBinaryMachine

open Turing Computability MachineComposition Reduction.Homogeneous

variable {D : Type} [Fintype D]

noncomputable def candidate (Γ : Language D) (d : ℕ) (bits : Bits) : Bits :=
  HomogeneousForwardMachine.binary Γ d ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))

noncomputable def candidateComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (candidate Γ d) := by
  have hraw:=MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  exact MachineComposition.comp hraw (HomogeneousForwardMachine.binaryComputableInPolyTime Γ d)

noncomputable def map (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck Γ d bits then candidate Γ d bits else RationalBinary.sinkBits Γ d label

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ d label) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) (candidateComputableInPolyTime Γ d)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding (RationalBinary.sinkBits Γ d label))

theorem candidate_encode (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    candidate Γ d ((BinaryInput.inputCodec Γ d).encode q)=
      HomogeneousForwardMachine.binary Γ d (BinaryInput.Unbounded.eraseInput q) := by
  rw [candidate,BinaryInput.Unbounded.input_encode_erase Γ d q,PrefixCodec.decode_encode,Option.getD_some]

theorem map_encode (Γ : Language D) (d : ℕ) (label : D → ℚ) (q : Input Γ d) :
    map Γ d label ((BinaryInput.inputCodec Γ d).encode q)=
      HomogeneousForwardMachine.binary Γ d (BinaryInput.Unbounded.eraseInput q) := by
  have h : InputValidationMachine.bitsCheck Γ d ((BinaryInput.inputCodec Γ d).encode q)=true := by
    rw [InputValidationMachine.bitsCheck_eq,PrefixCodec.decode_encode]
    rfl
  rw [map,h,if_pos rfl,candidate_encode]

theorem map_malformed (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) : map Γ d label bits=RationalBinary.sinkBits Γ d label := by
  rw [map,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem malformed_rejects (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) :
    map Γ d label bits∉RationalBinary.SAT (fixedLanguage Γ d label) := by
  rw [map_malformed Γ d label bits h]
  exact RationalBinary.sinkBits_not_mem Γ d label

end ImpDichotomy.Complexity.HomogeneousBinaryMachine
