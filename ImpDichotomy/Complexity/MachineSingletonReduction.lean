import ImpDichotomy.Complexity.SingletonSplitCorrectness
import ImpDichotomy.Complexity.MachineInputValidation
import ImpDichotomy.Complexity.CSPInputLanguage

/-!
# A total bit-string program for the singleton pin-removal reduction

The actual source validator selects between the full parser/split/gadget/writer
pipeline and a fixed canonical zero-query YES instance. Malformed source
words are therefore handled in the source-complement convention. The complete
map has a genuine polynomial-time machine certificate on every bit string.
-/

namespace ImpDichotomy.Complexity.SingletonReductionMachine

open Turing Computability MachineComposition
open Algorithm.NumberedConstants

variable {D : Type} [Fintype D] [DecidableEq D] {b k d : ℕ}

def zeroInput (Γ : Language D) (d : ℕ) : Input Γ d := ⟨[], [], ⟨[]⟩⟩
def yesBits : Bits := BinaryInput.Unbounded.inputCodec.encode ([], ([], []))

theorem yesBits_eq (Γ : Language D) (d : ℕ) : yesBits = (BinaryInput.inputCodec Γ d).encode (zeroInput Γ d) := by
  simpa only [yesBits, zeroInput, BinaryInput.Unbounded.eraseInput, List.map_nil] using
    (BinaryInput.Unbounded.input_encode_erase Γ d (zeroInput Γ d)).symm

theorem yesBits_mem (Γ : Language D) (d : ℕ) (label : D → ℚ) : yesBits ∈ BinaryInput.membershipLanguage Γ d label := by
  rw [yesBits_eq Γ d, BinaryInput.encode_mem_membershipLanguage]
  change (0 : MvPolynomial (Fin 0) ℚ) ∈ _
  exact Ideal.zero_mem _

noncomputable def candidate (Γ : Language D) (values : Fin b → D) (enumeration : D ≃ Fin k)
    (default : D) (G : SparsePolynomial D d) (bits : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode (PinRemovalMachine.transform Γ enumeration G
    (SingletonSplitMachine.extract Γ.relationCount values default
      ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], [])))))

noncomputable def candidateComputableInPolyTime (Γ : Language D) (values : Fin b → D)
    (enumeration : D ≃ Fin k) (default : D) (G : SparsePolynomial D d) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (candidate Γ values enumeration default G) := by
  have hd := UnboundedParserMachine.decodeComputableInPolyTime
  have hg := MachineComposition.comp hd (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have hs := MachineComposition.comp hg (SingletonSplitMachine.computableInPolyTime Γ.relationCount values default)
  simpa only [Function.comp_def, candidate] using MachineComposition.comp hs
    (PinRemovalMachine.encodeComputableInPolyTime Γ enumeration G)

noncomputable def map (Γ : Language D) (values : Fin b → D) (enumeration : D ≃ Fin k)
    (default : D) (G : SparsePolynomial D d) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck (language Γ values) 0 bits then
    candidate Γ values enumeration default G bits
  else yesBits

noncomputable def computableInPolyTime (Γ : Language D) (values : Fin b → D)
    (enumeration : D ≃ Fin k) (default : D) (G : SparsePolynomial D d) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ values enumeration default G) := by
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime (language Γ values) 0)
    (candidateComputableInPolyTime Γ values enumeration default G)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding yesBits)

end ImpDichotomy.Complexity.SingletonReductionMachine
