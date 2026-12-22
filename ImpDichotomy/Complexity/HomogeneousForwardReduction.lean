import ImpDichotomy.Complexity.HomogeneousForwardSoundness
import ImpDichotomy.Complexity.HomogeneousForwardCompleteness

/-! # The genuine binary forward reduction of Supplement E.1

The map writes actual finite rational CSP instances over the fixed language,
using ADD for every rational scaling. Both semantic directions and an
unconditional TM2 polynomial-time certificate are proved. The separate
restricted-circuit manifest and general inverse expansion are not asserted
by this forward theorem.
-/

namespace ImpDichotomy.Complexity.HomogeneousForwardReduction

open Turing Computability MachineComposition Reduction.Homogeneous

variable {D : Type} [Fintype D]

theorem raw_nonmembership_satisfiable (Γ : Language D) (d : ℕ) (label : D → ℚ) (q : Input Γ d)
    (h : q.polynomial.toMvPolynomial∉q.instance.vanishingIdeal label) :
    (NumberedRational.Solutions (fixedLanguage Γ d label)
      (HomogeneousForwardMachine.write Γ d (BinaryInput.Unbounded.eraseInput q))).Nonempty := by
  obtain ⟨ψ,hψ,hn⟩:=(not_mem_vanishingIdeal_iff q.instance label _).mp h
  apply HomogeneousForwardCompleteness.solutions_nonempty Γ d label q ψ hψ
  simpa only [evaluate,SparsePolynomial.eval_toMvPolynomial] using hn

theorem canonical_correct (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) (q : Input Γ d) :
    HomogeneousBinaryMachine.map Γ d label ((BinaryInput.inputCodec Γ d).encode q)∈RationalBinary.SAT (fixedLanguage Γ d label) ↔
      q.polynomial.toMvPolynomial∉q.instance.vanishingIdeal label := by
  rw [HomogeneousBinaryMachine.canonical_sat_iff_raw]
  exact ⟨HomogeneousForwardSoundness.raw_satisfiable_nonmembership label hinj q,
    raw_nonmembership_satisfiable Γ d label q⟩

theorem correct (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) (bits : Bits) :
    bits∈BinaryInput.nonmembershipLanguage Γ d label ↔
      HomogeneousBinaryMachine.map Γ d label bits∈RationalBinary.SAT (fixedLanguage Γ d label) := by
  constructor
  · rintro ⟨q,hq,hn⟩
    have hb : bits=(BinaryInput.inputCodec Γ d).encode q:=(BinaryInput.inputCodec_exact Γ d).decode bits q hq
    rw [hb]
    exact (canonical_correct Γ d label hinj q).mpr hn
  · intro ht
    cases hq : (BinaryInput.inputCodec Γ d).decode bits with
    | none => exact False.elim (HomogeneousBinaryMachine.malformed_rejects Γ d label bits hq ht)
    | some q =>
      have hr:=(HomogeneousBinaryMachine.decoded_sat_iff_raw Γ d label bits q hq).mp ht
      exact ⟨q,hq,HomogeneousForwardSoundness.raw_satisfiable_nonmembership label hinj q hr⟩

noncomputable def reduction (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) :
    ManyOneReduction (BinaryInput.nonmembershipLanguage Γ d label) (RationalBinary.SAT (fixedLanguage Γ d label)) where
  map := HomogeneousBinaryMachine.map Γ d label
  time := ⟨HomogeneousBinaryMachine.computableInPolyTime Γ d label⟩
  correct := correct Γ d label hinj

noncomputable def outputSizeBound (Γ : Language D) (d : ℕ) (label : D → ℚ) : Polynomial ℕ :=
  Polynomial.X+(HomogeneousBinaryMachine.computableInPolyTime Γ d label).time*
    Polynomial.C (MachineComposition.pushBound (HomogeneousBinaryMachine.computableInPolyTime Γ d label).tm)

theorem output_length_le (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits) :
    (HomogeneousBinaryMachine.map Γ d label bits).length≤(outputSizeBound Γ d label).eval bits.length := by
  let h:=HomogeneousBinaryMachine.computableInPolyTime Γ d label
  have hb:=MachineComposition.outputsInTime_length h.tm _ _ _ (h.outputsFun bits)
  simp only [List.length_map] at hb
  simpa only [outputSizeBound,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C] using hb

theorem output_finite_size (Γ : Language D) (d : ℕ) (label : D → ℚ) (bits : Bits) :
    ∃ q : Input (RationalBinary.metadataLanguage (fixedLanguage Γ d label)) 0,
      (BinaryInput.inputCodec _ 0).decode (HomogeneousBinaryMachine.map Γ d label bits)=some q ∧ q.polynomial.terms=[] ∧
      q.declarations.length≤(outputSizeBound Γ d label).eval bits.length ∧
      q.constraints.length≤(outputSizeBound Γ d label).eval bits.length := by
  obtain ⟨q,hq,hp⟩:=HomogeneousBinaryMachine.output_decodes_finite Γ d label bits
  refine ⟨q,hq,hp,?_,?_⟩
  · exact (BinaryInput.decoded_declarations_le_input_length _ _ _ q hq).trans (output_length_le Γ d label bits)
  · exact (BinaryInput.decoded_constraints_le_input_length _ _ _ q hq).trans (output_length_le Γ d label bits)

end ImpDichotomy.Complexity.HomogeneousForwardReduction
