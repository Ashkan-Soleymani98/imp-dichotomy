import ImpDichotomy.Complexity.MachineOutsideKernelScan

/-! # Exact first-supported semantics of the actual kernel scan -/

namespace ImpDichotomy.Complexity.OutsideKernelScanMachine

open Algorithm LinearAlgebra

variable {D : Type} [Fintype D] {k n d s : ℕ}

def selectTest {A : Type} (test : A → Bool) (fallback : A) (xs : List A) : Bool × A :=
  let answer := FindFirstMachine.select Prod.fst (false, fallback) (xs.map (fun a => (test a, a)))
  (answer.1, answer.2.2)

theorem selectTest_firstSupported {A : Type} (test : A → Bool) (fallback : A) (xs : List A) :
    selectTest test fallback xs = match (firstSupported test xs).1 with
      | none => (false, fallback)
      | some a => (true, a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ht : test a <;> simp only [selectTest, List.map_cons, FindFirstMachine.select,
      firstSupported, ht, Bool.false_eq_true, ↓reduceIte] at *
    exact ih

theorem firstSupported_map {A B : Type} (test : B → Bool) (f : A → B) (xs : List A) :
    (firstSupported test (xs.map f)).1 = (firstSupported (test ∘ f) xs).1.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ht : test (f a) <;> simp only [List.map_cons, firstSupported, Function.comp_apply,
      ht, Bool.false_eq_true, ↓reduceIte, Option.map_some] at *
    exact ih

noncomputable def typedTest (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (decider : Bits → Bool) (q : Input Γ s) (row : Row (finiteMonomials q.declarations.length d).length) : Bool :=
  testRow Γ domain label d decider (RationalRowMachine.canonicalRow row, BinaryInput.Unbounded.eraseInput q)

theorem scan_canonical (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (decider : Bits → Bool) (q : Input Γ s) (selected : List (Fin q.declarations.length → D)) :
    scan Γ domain label d decider (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q) =
      match (firstSupported (typedTest Γ domain label decider q)
        (LinearAlgebra.kernelRows (selected.map (finiteMonomialEvaluation d label)))).1 with
      | none => (false, [])
      | some row => (true, RationalRowMachine.canonicalRow row) := by
  have hd : (BinaryInput.Unbounded.eraseInput q).1 = List.replicate q.declarations.length () := by
    change q.declarations = _
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  unfold scan
  rw [kernelRows_canonical label selected _ hd]
  change selectTest (fun row => testRow Γ domain label d decider (row, BinaryInput.Unbounded.eraseInput q)) []
    ((LinearAlgebra.kernelRows (selected.map (finiteMonomialEvaluation d label))).map RationalRowMachine.canonicalRow) = _
  rw [selectTest_firstSupported, firstSupported_map]
  have ht : ((fun row => testRow Γ domain label d decider (row, BinaryInput.Unbounded.eraseInput q)) ∘
      (RationalRowMachine.canonicalRow (n := (finiteMonomials q.declarations.length d).length))) =
        typedTest Γ domain label decider q := rfl
  rw [ht]
  cases h : (firstSupported (typedTest Γ domain label decider q)
    (LinearAlgebra.kernelRows (selected.map (finiteMonomialEvaluation d label)))).1 <;> rfl

omit [Fintype D] in
theorem typedTest_correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (Algorithm.NumberedSingletons.language Γ domain))
    (q : Input Γ s) (row : Row (finiteMonomials q.declarations.length d).length) :
    typedTest Γ domain label decider q row = true ↔
      ∃ φ ∈ q.instance.Solutions, rowDot row (finiteMonomialEvaluation d label φ) ≠ 0 := by
  simpa [typedTest, testRow, HasPinnedWitness, ExtendsPins] using
    PinnedRowQueryMachine.correct Γ domain label hΓ decider hdecider q row []

end ImpDichotomy.Complexity.OutsideKernelScanMachine
