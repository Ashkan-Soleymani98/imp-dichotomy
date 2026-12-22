import ImpDichotomy.Complexity.MachineNumberedWitness

/-! # Actual solution-array extraction for a nonzero kernel-row query

The complete self-reduction uses the original singleton-CSP decider. Every
variable slot is explicitly traversed, and all oracle calls and dynamic
assignment lookups are backed by finite TM2 polynomial-time certificates.
-/

namespace ImpDichotomy.Complexity.PinnedRowWitnessMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d s : ℕ}

abbrev Context := List RationalCoefficient × BinaryInput.Unbounded.InputData
def contextEncoding : FinEncoding Context := ProductMachine.encoding RationalRowMachine.encoding UnboundedParserMachine.inputEncoding

def alphabet (domain : D ≃ Fin k) : List D := List.ofFn domain.symm

omit [Fintype D] in
theorem alphabet_complete (domain : D ≃ Fin k) (a : D) : a ∈ alphabet domain :=
  List.mem_ofFn.mpr ⟨domain a, domain.symm_apply_apply a⟩

noncomputable def oracle (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (pair : PinSearchMachine.Pins D × Context) : Bool :=
  PinnedRowQueryMachine.nonzero Γ domain label d decider (pair.2.1, (pair.1, pair.2.2))

noncomputable def oracleComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (PinSearchMachine.contextEncoding (D := D) contextEncoding) finEncodingBoolBool
      (oracle Γ domain label d decider) := by
  let ep := NumberedPinMachine.pinsEncoding (D := D)
  have hp := productFirstTotalComputableInPolyTime ep contextEncoding
  have hc := productSecondTotalComputableInPolyTime ep contextEncoding
  have hr := MachineComposition.comp hc (productFirstTotalComputableInPolyTime RationalRowMachine.encoding UnboundedParserMachine.inputEncoding)
  have hraw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime RationalRowMachine.encoding UnboundedParserMachine.inputEncoding)
  have hargs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hraw)
  exact MachineComposition.comp hargs (PinnedRowQueryMachine.computableInPolyTime Γ domain label d decider htime)

def prepare (pair : Context) : List Unit × Context := (pair.2.1, pair)

noncomputable def prepareComputableInPolyTime :
    TM2ComputableInPolyTime contextEncoding (ProductMachine.encoding UnitVectorMachine.columnsEncoding contextEncoding) prepare := by
  have hraw := productSecondTotalComputableInPolyTime RationalRowMachine.encoding UnboundedParserMachine.inputEncoding
  have hd := MachineComposition.comp (MachineComposition.comp hraw
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)))
    TaylorBinaryMachine.declarationAdapter
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd (idComputableInPolyTime contextEncoding)

noncomputable def find (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (pair : Context) : Bool × List D :=
  NumberedWitnessMachine.run (alphabet domain) default (oracle Γ domain label d decider) (prepare pair)

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime contextEncoding (WitnessSearchMachine.outputEncoding (D := D))
      (find Γ domain label d default decider) :=
  MachineComposition.comp prepareComputableInPolyTime
    (NumberedWitnessMachine.computableInPolyTime contextEncoding (alphabet domain) default
      (oracle Γ domain label d decider) (oracleComputableInPolyTime Γ domain label d decider htime))

omit [Fintype D] in
theorem find_length (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (pair : Context) :
    (find Γ domain label d default decider pair).2.length = pair.2.1.length :=
  NumberedWitnessMachine.run_length _ _ _ _

omit [Fintype D] in
theorem decode_exact [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (default : D) (decider : Bits → Bool) (q : Input Γ s)
    (row : Row (finiteMonomials q.declarations.length d).length) :
    NumberedWitnessMachine.decodeResult default q.declarations.length
      (find Γ domain label d default decider (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q)) =
      (witnessSearch (alphabet domain) default (List.finRange q.declarations.length)
        (fun pins => oracle Γ domain label d decider
          (pins.map (fun p => (p.1.val,p.2)), (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q)))).1 := by
  have hd : q.declarations = List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q) =
      (List.replicate q.declarations.length (), (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q)) :=
    Prod.ext hd rfl
  unfold find
  rw [hp]
  exact NumberedWitnessMachine.run_decode _ _ _ _ _ _ (fun _ => rfl)

omit [Fintype D] in
theorem find_sound [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) (row : Row (finiteMonomials q.declarations.length d).length) (φ : Fin q.declarations.length → D)
    (h : NumberedWitnessMachine.decodeResult default q.declarations.length
      (find Γ domain label d default decider (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q)) = some φ) :
    φ ∈ q.instance.Solutions ∧ rowDot row (finiteMonomialEvaluation d label φ) ≠ 0 := by
  rw [decode_exact] at h
  exact witnessSearch_sound (alphabet domain) (alphabet_complete domain) default (List.finRange q.declarations.length)
    (fun x => List.mem_finRange x) _ _ (PinnedRowQueryMachine.correct Γ domain label hΓ decider hdecider q row) φ h

omit [Fintype D] in
theorem find_none_iff [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) (row : Row (finiteMonomials q.declarations.length d).length) :
    NumberedWitnessMachine.decodeResult default q.declarations.length
      (find Γ domain label d default decider (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q)) = none ↔
      ¬∃ φ ∈ q.instance.Solutions, rowDot row (finiteMonomialEvaluation d label φ) ≠ 0 := by
  rw [decode_exact]
  exact witnessSearch_none_iff (alphabet domain) (alphabet_complete domain) default (List.finRange q.declarations.length)
    (fun x => List.mem_finRange x) _ _ (PinnedRowQueryMachine.correct Γ domain label hΓ decider hdecider q row)

end ImpDichotomy.Complexity.PinnedRowWitnessMachine
