import ImpDichotomy.Complexity.HomogeneousManifestForwardCorrectness

/-! # The all-word binary forward reduction into the explicit circuit family -/

namespace ImpDichotomy.Complexity.HomogeneousManifestForwardReduction

open Turing Computability MachineComposition

variable {D : Type} [Fintype D]

def candidate (bits : Bits) : Bits := HomogeneousManifestForwardMachine.binary
  ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))

noncomputable def candidateComputableInPolyTime : TM2ComputableInPolyTime bitsEncoding bitsEncoding candidate := by
  have hr:=MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  simpa only [Function.comp_def,candidate] using MachineComposition.comp hr HomogeneousManifestForwardMachine.binaryComputableInPolyTime

def map (Γ : Language D) (d : ℕ) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck Γ d bits then candidate bits else []

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ d) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) candidateComputableInPolyTime
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding [])

theorem candidate_encode (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    candidate ((BinaryInput.inputCodec Γ d).encode q)=HomogeneousManifestForwardMachine.binary (BinaryInput.Unbounded.eraseInput q) := by
  rw [candidate,BinaryInput.Unbounded.input_encode_erase,BinaryInput.Unbounded.inputCodec.decode_encode,Option.getD_some]

theorem map_encode (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    map Γ d ((BinaryInput.inputCodec Γ d).encode q)=HomogeneousManifestForwardMachine.binary (BinaryInput.Unbounded.eraseInput q) := by
  have hb : InputValidationMachine.bitsCheck Γ d ((BinaryInput.inputCodec Γ d).encode q)=true := by
    rw [InputValidationMachine.bitsCheck_eq,(BinaryInput.inputCodec Γ d).decode_encode]
    rfl
  simp only [map,hb,↓reduceIte,candidate_encode]

theorem map_malformed (Γ : Language D) (d : ℕ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) : map Γ d bits=[] := by
  have hb : InputValidationMachine.bitsCheck Γ d bits=false := by rw [InputValidationMachine.bitsCheck_eq,h]; rfl
  simp only [map,hb,Bool.false_eq_true,↓reduceIte]

theorem empty_not_mem (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    []∉HomogeneousInverseReduction.language Γ d label := by
  rintro ⟨raw,hr,hv,hs⟩
  have he : HomogeneousExpansionMachine.codec.decode []=none := rfl
  rw [he] at hr
  contradiction

theorem correct (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) (bits : Bits) :
    bits∈BinaryInput.nonmembershipLanguage Γ d label ↔ map Γ d bits∈HomogeneousInverseReduction.language Γ d label := by
  cases hq : (BinaryInput.inputCodec Γ d).decode bits with
  | none =>
    rw [map_malformed Γ d bits hq]
    constructor
    · rintro ⟨q,he,hn⟩
      rw [hq] at he
      contradiction
    · intro h
      exact False.elim (empty_not_mem Γ d label h)
  | some q =>
    have hb : bits=(BinaryInput.inputCodec Γ d).encode q := (BinaryInput.inputCodec_exact Γ d).decode bits q hq
    rw [hb,map_encode,BinaryInput.encode_mem_nonmembershipLanguage]
    exact (HomogeneousManifestForwardCorrectness.canonical_correct label hinj q).symm

noncomputable def reduction (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) :
    ManyOneReduction (BinaryInput.nonmembershipLanguage Γ d label) (HomogeneousInverseReduction.language Γ d label) where
  map := map Γ d
  time := ⟨computableInPolyTime Γ d⟩
  correct := correct Γ d label hinj

end ImpDichotomy.Complexity.HomogeneousManifestForwardReduction
