import ImpDichotomy.Complexity.MachineTaylorEvaluationBinary

/-! # Actual nonzero kernel-row queries under stack-held pins

Additional matrix-projection pins are concatenated with the current witness
search pins, then solved by the original concrete singleton-CSP decider.
This needs no tractability premise for an iterated singleton expansion.
The row polynomial is written in the actual bounded-monomial coordinates.
-/

namespace ImpDichotomy.Complexity.PinnedRowQueryMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d s : ℕ}

def contextEncoding : FinEncoding (List (ℕ × D) × BinaryInput.Unbounded.InputData) :=
  ProductMachine.encoding NumberedPinMachine.pinsEncoding UnboundedParserMachine.inputEncoding

def encoding : FinEncoding (List RationalCoefficient × (List (ℕ × D) × BinaryInput.Unbounded.InputData)) :=
  ProductMachine.encoding RationalRowMachine.encoding contextEncoding

def solve (Γ : Language D) (domain : D ≃ Fin k) (decider : Bits → Bool)
    (pair : List (ℕ × D) × (List (ℕ × D) × BinaryInput.Unbounded.InputData)) : Bool :=
  PinnedSolverMachine.solve Γ domain decider (pair.1 ++ pair.2.1, pair.2.2)

noncomputable def solveComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (decider : Bits → Bool)
    (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (ProductMachine.encoding NumberedPinMachine.pinsEncoding (contextEncoding (D := D)))
      finEncodingBoolBool (solve Γ domain decider) := by
  let ep := NumberedPinMachine.pinsEncoding (D := D)
  have hx := productFirstTotalComputableInPolyTime ep (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime ep (contextEncoding (D := D))
  have hb := MachineComposition.comp hc (productFirstTotalComputableInPolyTime ep UnboundedParserMachine.inputEncoding)
  have hr := MachineComposition.comp hc (productSecondTotalComputableInPolyTime ep UnboundedParserMachine.inputEncoding)
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hb)
    (FoldMachine.appendComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  simpa only [Function.comp_def, solve] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hr) (PinnedSolverMachine.computableInPolyTime Γ domain decider htime)

def prepare (d : ℕ) (pair : List RationalCoefficient × (List (ℕ × D) × BinaryInput.Unbounded.InputData)) :
    List Unit × (List SparseQueryMachine.TermData × (List (ℕ × D) × BinaryInput.Unbounded.InputData)) :=
  (pair.2.2.1, (CoefficientPolynomialMachine.terms d (pair.2.2.1, pair.1), pair.2))

noncomputable def prepareComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D)) (TaylorMembershipCoreMachine.encoding (contextEncoding (D := D))) (prepare d) := by
  let ec := contextEncoding (D := D)
  have hv := productFirstTotalComputableInPolyTime RationalRowMachine.encoding ec
  have hc := productSecondTotalComputableInPolyTime RationalRowMachine.encoding ec
  have hr := MachineComposition.comp hc (productSecondTotalComputableInPolyTime NumberedPinMachine.pinsEncoding UnboundedParserMachine.inputEncoding)
  have hd := MachineComposition.comp (MachineComposition.comp hr
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)))
    TaylorBinaryMachine.declarationAdapter
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hv)
    (CoefficientPolynomialMachine.computableInPolyTime d)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hc)

noncomputable def isZero (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (pair : List RationalCoefficient × (List (ℕ × D) × BinaryInput.Unbounded.InputData)) : Bool :=
  TaylorMembershipCoreMachine.check domain label d (solve Γ domain decider) (prepare d pair)

noncomputable def isZeroComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (isZero Γ domain label d decider) :=
  MachineComposition.comp (prepareComputableInPolyTime d)
    (TaylorMembershipCoreMachine.computableInPolyTime domain label d contextEncoding (solve Γ domain decider)
      (solveComputableInPolyTime Γ domain decider htime))

noncomputable def nonzero (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (pair : List RationalCoefficient × (List (ℕ × D) × BinaryInput.Unbounded.InputData)) : Bool :=
  !(isZero Γ domain label d decider pair)

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (nonzero Γ domain label d decider) :=
  MachineComposition.comp (isZeroComputableInPolyTime Γ domain label d decider htime) booleanNotComputableInPolyTime

omit [Fintype D] in
theorem pinListSatisfiable_pinned_iff {Γ : Language D} {n : ℕ} (domain : D ≃ Fin k)
    (P : Instance Γ (Fin n)) (base more : List (Fin n × D)) :
    Reduction.PinListSatisfiable (NumberedSingletons.pinnedInstance domain P base) more ↔
      Reduction.PinListSatisfiable P (more ++ base) := by
  constructor
  · rintro ⟨φ, hφ, hmore⟩
    obtain ⟨hP, hbase⟩ := (NumberedSingletons.pinnedInstance_solution_iff domain P base φ).mp hφ
    refine ⟨φ, hP, ?_⟩
    intro x a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hmore x a ha
    · exact hbase x a ha
  · rintro ⟨φ, hP, hpins⟩
    refine ⟨φ, (NumberedSingletons.pinnedInstance_solution_iff domain P base φ).mpr ⟨hP, ?_⟩, ?_⟩
    · intro x a ha
      exact hpins x a (List.mem_append_right _ ha)
    · intro x a ha
      exact hpins x a (List.mem_append_left _ ha)

omit [Fintype D] in
theorem isZero_correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) (row : Row (finiteMonomials q.declarations.length d).length)
    (base : List (Fin q.declarations.length × D)) :
    isZero Γ domain label d decider (RationalRowMachine.canonicalRow row,
      (base.map (fun p => (p.1.val, p.2)), BinaryInput.Unbounded.eraseInput q)) = true ↔
      (coefficientQuery row).toMvPolynomial ∈ pinnedVanishingIdeal q.instance label base := by
  let solver := solve Γ domain decider
  let context := (base.map (fun p => (p.1.val, p.2)), BinaryInput.Unbounded.eraseInput q)
  let P := NumberedSingletons.pinnedInstance domain q.instance base
  let oracle := fun more : List (Fin q.declarations.length × D) =>
    solver (more.map (fun p => (p.1.val, p.2)), context)
  have horacle : ∀ more, oracle more = true ↔ Reduction.PinListSatisfiable P more := by
    intro more
    rw [pinListSatisfiable_pinned_iff]
    simpa only [oracle, solver, solve, context, List.map_append] using
      PinnedSolverMachine.solve_correct domain decider hdecider q (more ++ base)
  have hd : q.declarations = List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare d (RationalRowMachine.canonicalRow row, context) =
      (List.replicate q.declarations.length (), (coefficientQuery row).terms.map IndexedPolynomialMachine.prepareTerm, context) := by
    unfold prepare
    change (q.declarations, CoefficientPolynomialMachine.terms d (q.declarations, RationalRowMachine.canonicalRow row), context) = _
    refine Prod.ext hd (Prod.ext ?_ rfl)
    exact (congrArg (fun decls => CoefficientPolynomialMachine.terms d
      (decls, RationalRowMachine.canonicalRow row)) hd).trans (CoefficientPolynomialMachine.terms_canonical row)
  unfold isZero
  rw [hp]
  have hc := TaylorMembershipCoreMachine.check_correct domain label
    ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr hΓ) P (coefficientQuery row) solver oracle context
    horacle (fun _ => rfl)
  rw [hc]
  rw [mem_vanishingIdeal, mem_pinnedVanishingIdeal_iff]
  simp only [P, NumberedSingletons.pinnedInstance_solution_iff, and_imp]

omit [Fintype D] in
theorem correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) (row : Row (finiteMonomials q.declarations.length d).length)
    (base : List (Fin q.declarations.length × D)) :
    nonzero Γ domain label d decider (RationalRowMachine.canonicalRow row,
      (base.map (fun p => (p.1.val, p.2)), BinaryInput.Unbounded.eraseInput q)) = true ↔
      HasPinnedWitness {φ ∈ q.instance.Solutions | rowDot row (finiteMonomialEvaluation d label φ) ≠ 0} base := by
  rw [nonzero, Bool.not_eq_true_eq_eq_false, ← Bool.eq_false_eq_not_eq_true,
    isZero_correct Γ domain label hΓ decider hdecider q row base, not_mem_pinnedVanishingIdeal_iff]
  simp only [evaluate, SparsePolynomial.eval_toMvPolynomial, coefficientQuery_value]

end ImpDichotomy.Complexity.PinnedRowQueryMachine
