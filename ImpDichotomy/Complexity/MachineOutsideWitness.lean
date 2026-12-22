import ImpDichotomy.Complexity.OutsideKernelScanCorrectness

/-! # An actual complete outside-span solution finder -/

namespace ImpDichotomy.Complexity.OutsideWitnessMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d s : ℕ}

noncomputable def find (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (pair : List (List D) × BinaryInput.Unbounded.InputData) : Bool × List D :=
  let scanned := OutsideKernelScanMachine.scan Γ domain label d decider pair
  if scanned.1 then PinnedRowWitnessMachine.find Γ domain label d default decider (scanned.2, pair.2) else (false, [])

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (OutsideKernelScanMachine.encoding (D := D)) (WitnessSearchMachine.outputEncoding (D := D))
      (find Γ domain label d default decider) := by
  have hs := OutsideKernelScanMachine.computableInPolyTime Γ domain label d decider htime
  have hf := MachineComposition.comp hs
    (productFirstTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  have hv := MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  have hr := productSecondTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hfind := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hr)
    (PinnedRowWitnessMachine.computableInPolyTime Γ domain label d default decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ WitnessSearchMachine.outputEncoding ProductMachine.Symbol.separator hf hfind
    (constantEncodedComputableInPolyTime _ WitnessSearchMachine.outputEncoding (false, []))

omit [Fintype D] in
theorem find_length_of_success (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (pair : List (List D) × BinaryInput.Unbounded.InputData)
    (h : (find Γ domain label d default decider pair).1 = true) :
    (find Γ domain label d default decider pair).2.length = pair.2.1.length := by
  unfold find at *
  dsimp only at h ⊢
  cases hs : (OutsideKernelScanMachine.scan Γ domain label d decider pair).1
  · simp [hs] at h
  · simpa only [hs, ↓reduceIte] using PinnedRowWitnessMachine.find_length Γ domain label d default decider
      ((OutsideKernelScanMachine.scan Γ domain label d decider pair).2, pair.2)

noncomputable def typedFind (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (q : Input Γ s) (selected : List (Fin q.declarations.length → D)) :
    Option (Fin q.declarations.length → D) :=
  NumberedWitnessMachine.decodeResult default q.declarations.length
    (find Γ domain label d default decider (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q))

theorem typedFind_some_sound [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) (selected : List (Fin q.declarations.length → D)) (φ : Fin q.declarations.length → D)
    (h : typedFind Γ domain label d default decider q selected = some φ) :
    φ ∈ q.instance.Solutions ∧ finiteMonomialEvaluation d label φ ∉ selectedEvaluationSpan (finiteMonomialEvaluation d label) selected := by
  unfold typedFind find at h
  rw [OutsideKernelScanMachine.scan_canonical] at h
  cases hs : (firstSupported (OutsideKernelScanMachine.typedTest Γ domain label decider q)
    (LinearAlgebra.kernelRows (selected.map (finiteMonomialEvaluation d label)))).1 with
  | none => simp [hs, NumberedWitnessMachine.decodeResult] at h
  | some row =>
    simp only [hs, ↓reduceIte] at h
    have hφ := PinnedRowWitnessMachine.find_sound Γ domain label hΓ default decider hdecider q row φ h
    have hr := (firstSupported_some _ _ row hs).1
    refine ⟨hφ.1, ?_⟩
    intro hin
    exact hφ.2 ((mem_rowSpan_iff_kernelRows_zero _ _).mp hin row hr)

theorem typedFind_none_complete [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) (selected : List (Fin q.declarations.length → D))
    (h : typedFind Γ domain label d default decider q selected = none) :
    ∀ φ ∈ q.instance.Solutions, finiteMonomialEvaluation d label φ ∈ selectedEvaluationSpan (finiteMonomialEvaluation d label) selected := by
  unfold typedFind find at h
  rw [OutsideKernelScanMachine.scan_canonical] at h
  cases hs : (firstSupported (OutsideKernelScanMachine.typedTest Γ domain label decider q)
    (LinearAlgebra.kernelRows (selected.map (finiteMonomialEvaluation d label)))).1 with
  | none =>
    intro φ hφ
    apply (mem_rowSpan_iff_kernelRows_zero _ _).mpr
    intro row hr
    by_contra hn
    have ht := (OutsideKernelScanMachine.typedTest_correct Γ domain label hΓ decider hdecider q row).mpr ⟨φ,hφ,hn⟩
    obtain ⟨other, ho⟩ := firstSupported_complete _ _ ⟨row,hr,ht⟩
    rw [hs] at ho
    contradiction
  | some row =>
    simp only [hs, ↓reduceIte] at h
    have hn := (PinnedRowWitnessMachine.find_none_iff Γ domain label hΓ default decider hdecider q row).mp h
    have ht := (firstSupported_some _ _ row hs).2
    exact False.elim (hn ((OutsideKernelScanMachine.typedTest_correct Γ domain label hΓ decider hdecider q row).mp ht))

theorem typedFind_correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) : OutsideFinderCorrect (finiteMonomialEvaluation d label) q.instance.Solutions
      (typedFind Γ domain label d default decider q) where
  some_sound := typedFind_some_sound Γ domain label hΓ default decider hdecider q
  none_complete := typedFind_none_complete Γ domain label hΓ default decider hdecider q

end ImpDichotomy.Complexity.OutsideWitnessMachine
