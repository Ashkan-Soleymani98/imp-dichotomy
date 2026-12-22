import ImpDichotomy.Complexity.MachineTaylorIdealPolynomials
import ImpDichotomy.Complexity.MachineTaylorBinary

/-! # Binary Taylor basis-output programs from actual singleton-CSP tractability

External sparse input bits are parsed and validated by the checked machines.
The original query is ignored by the basis computation. Malformed words return
an empty list. On every canonical input, the output is a basis of the complete
degree-bounded vanishing ideal. No matrix, size or oracle-time premise occurs;
the single source premise is genuine InP of the concrete singleton CSP.
-/

namespace ImpDichotomy.Complexity.TaylorBasisBinaryMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d : ℕ}

def prepare (raw : BinaryInput.Unbounded.InputData) : List Unit × BinaryInput.Unbounded.InputData := (raw.1, raw)

noncomputable def prepareComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding
      (ProductMachine.encoding UnitVectorMachine.columnsEncoding UnboundedParserMachine.inputEncoding) prepare := by
  have hd := MachineComposition.comp
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (idComputableInPolyTime UnboundedParserMachine.inputEncoding)

noncomputable def rawPolynomials (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (raw : BinaryInput.Unbounded.InputData) : List (List SparseQueryMachine.TermData) :=
  TaylorIdealPolynomialMachine.polynomials domain label d (PinnedSolverMachine.solve Γ domain decider) (prepare raw)

noncomputable def rawPolynomialsComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding TaylorIdealPolynomialMachine.outputEncoding
      (rawPolynomials Γ domain label d decider) :=
  MachineComposition.comp prepareComputableInPolyTime
    (TaylorIdealPolynomialMachine.computableInPolyTime domain label d UnboundedParserMachine.inputEncoding
      (PinnedSolverMachine.solve Γ domain decider) (PinnedSolverMachine.computableInPolyTime Γ domain decider htime))

noncomputable def polynomials (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (bits : Bits) : List (List SparseQueryMachine.TermData) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawPolynomials Γ domain label d decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], [])))
  else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding
      (polynomials Γ domain label d decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have hp := MachineComposition.comp hd (rawPolynomialsComputableInPolyTime Γ domain label d decider htime)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hp
    (constantEncodedComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding [])

omit [Fintype D] in
theorem polynomials_malformed (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (decider : Bits → Bool) (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits = none) :
    polynomials Γ domain label d decider bits = [] := by
  rw [polynomials, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem encode_basis_spec [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k)
    (label : D → ℚ) (hΓ : HasTaylor Γ) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
      polynomials Γ domain label d decider ((BinaryInput.inputCodec Γ d).encode q) =
        bs.map (fun b => TaylorIdealPolynomialMachine.erasePolynomial (coefficientQuery b.row)) ∧
      LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) ∧
      (∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
        f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
          f.totalDegree ≤ d ∧ f ∈ q.instance.vanishingIdeal label) ∧
      bs.length ≤ (q.declarations.length+d).choose d := by
  rw [polynomials, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase, PrefixCodec.decode_encode, Option.getD_some]
  let solver := PinnedSolverMachine.solve Γ domain decider
  let oracle := fun pins : List (Fin q.declarations.length × D) =>
    solver (pins.map (fun p => (p.1.val, p.2)), BinaryInput.Unbounded.eraseInput q)
  have horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable q.instance pins :=
    PinnedSolverMachine.solve_correct domain decider hdecider q
  have hd : q.declarations = List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare (BinaryInput.Unbounded.eraseInput q) =
      (List.replicate q.declarations.length (), BinaryInput.Unbounded.eraseInput q) := Prod.ext hd rfl
  unfold rawPolynomials
  rw [hp]
  exact TaylorIdealPolynomialMachine.basis_spec domain hΓ label q.instance solver oracle
    (BinaryInput.Unbounded.eraseInput q) horacle (fun _ => rfl)

theorem exists_ideal_basis_program_of_singletonCSP_inP (Γ : Language D) (domain : D ≃ Fin k)
    (label : D → ℚ) (hΓ : HasTaylor Γ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃ program : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding program) ∧
      ∀ q : Input Γ d,
        ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
          program ((BinaryInput.inputCodec Γ d).encode q) =
            bs.map (fun b => TaylorIdealPolynomialMachine.erasePolynomial (coefficientQuery b.row)) ∧
          LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) ∧
          (∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
            f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
              f.totalDegree ≤ d ∧ f ∈ q.instance.vanishingIdeal label) ∧
          bs.length ≤ (q.declarations.length+d).choose d := by
  classical
  obtain ⟨decider, ⟨htime⟩, hdecider⟩ := hCSP
  exact ⟨polynomials Γ domain label d decider, ⟨computableInPolyTime Γ domain label d decider htime⟩,
    encode_basis_spec Γ domain label hΓ decider hdecider⟩

end ImpDichotomy.Complexity.TaylorBasisBinaryMachine
