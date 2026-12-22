import ImpDichotomy.Complexity.HomogeneousForwardValidation
import ImpDichotomy.Reduction.Homogeneous.NumberedRationalSemantics

/-! # All forward outputs decode to finite rational instances

This closes syntax, finite-variable bounds, and the equivalence between
binary target semantics and the writer's numbered rational constraints.
The source nonmembership equivalence is a separate remaining theorem.
-/

namespace ImpDichotomy.Complexity.HomogeneousBinaryMachine

open Reduction.Homogeneous BinaryInput.Unbounded

variable {D : Type} [Fintype D]

private theorem sat_iff_of_decode (Λ : RationalLanguage) (bits : Bits) (q : Input (RationalBinary.metadataLanguage Λ) 0)
    (hd : (BinaryInput.inputCodec _ 0).decode bits=some q) :
    bits∈RationalBinary.SAT Λ ↔ q.polynomial.terms=[] ∧ (RationalBinary.finiteInstance q).Solutions.Nonempty := by
  change (∃ q', (BinaryInput.inputCodec _ 0).decode bits=some q' ∧ q'.polynomial.terms=[] ∧
    (RationalBinary.finiteInstance q').Solutions.Nonempty) ↔ _
  rw [hd]
  constructor
  · rintro ⟨q',he,hp,hs⟩
    have hq : q=q':=Option.some.inj he
    subst q'
    exact ⟨hp,hs⟩
  · exact fun h => ⟨q,rfl,h⟩

theorem raw_sat_iff_binary (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData) (hv : Valid Γ d raw) :
    HomogeneousForwardMachine.binary Γ d raw∈RationalBinary.SAT (fixedLanguage Γ d label) ↔
      (NumberedRational.Solutions (fixedLanguage Γ d label) (HomogeneousForwardMachine.write Γ d raw)).Nonempty := by
  obtain ⟨q,hd,he,hp⟩:=HomogeneousForwardMachine.binary_decodes_finite Γ d label raw hv
  rw [sat_iff_of_decode _ _ q hd,hp]
  simp only [true_and]
  have hs:=NumberedRational.input_satisfiable_iff q
  rw [he] at hs
  exact hs.symm

theorem output_decodes_finite (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits) :
    ∃ q : Input (RationalBinary.metadataLanguage (fixedLanguage Γ d label)) 0,
      (BinaryInput.inputCodec _ 0).decode (map Γ d label bits)=some q ∧ q.polynomial.terms=[] := by
  cases hs : (BinaryInput.inputCodec Γ d).decode bits with
  | none =>
    refine ⟨RationalBinary.sinkInput Γ d label,?_,rfl⟩
    rw [map_malformed Γ d label bits hs,RationalBinary.sinkBits,PrefixCodec.decode_encode]
  | some source =>
    have hb : bits=(BinaryInput.inputCodec Γ d).encode source:=
      (BinaryInput.inputCodec_exact Γ d).decode bits source hs
    rw [hb,map_encode]
    obtain ⟨q,hd,_,hp⟩:=HomogeneousForwardMachine.binary_decodes_finite Γ d label (eraseInput source) (valid_erase Γ d source)
    exact ⟨q,hd,hp⟩

theorem canonical_sat_iff_raw (Γ : Language D) (d : ℕ) (label : D → ℚ) (q : Input Γ d) :
    map Γ d label ((BinaryInput.inputCodec Γ d).encode q)∈RationalBinary.SAT (fixedLanguage Γ d label) ↔
      (NumberedRational.Solutions (fixedLanguage Γ d label) (HomogeneousForwardMachine.write Γ d (eraseInput q))).Nonempty := by
  rw [map_encode]
  exact raw_sat_iff_binary Γ d label (eraseInput q) (valid_erase Γ d q)

theorem decoded_sat_iff_raw (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits) (q : Input Γ d)
    (hq : (BinaryInput.inputCodec Γ d).decode bits=some q) :
    map Γ d label bits∈RationalBinary.SAT (fixedLanguage Γ d label) ↔
      (NumberedRational.Solutions (fixedLanguage Γ d label) (HomogeneousForwardMachine.write Γ d (eraseInput q))).Nonempty := by
  have hb : bits=(BinaryInput.inputCodec Γ d).encode q:=(BinaryInput.inputCodec_exact Γ d).decode bits q hq
  rw [hb]
  exact canonical_sat_iff_raw Γ d label q

end ImpDichotomy.Complexity.HomogeneousBinaryMachine
