import ImpDichotomy.Complexity.MachineFoldRawFractions

/-!
# Exact compatibility of machine folds and verifier evaluation

These identities compare the unreduced numerator/denominator records, not
merely their rational values.
-/

namespace ImpDichotomy.Complexity.RawFractionFoldMachine

private theorem coefficient_ext {a b : RationalCoefficient}
    (hn : a.numerator = b.numerator) (hd : a.denominator = b.denominator) : a = b := by
  cases a
  cases b
  cases hn
  cases hd
  rfl

theorem rawMul_assoc (a b c : RationalCoefficient) :
    (a.rawMul b).rawMul c = a.rawMul (b.rawMul c) := by
  apply coefficient_ext <;> simp only [RationalCoefficient.rawMul] <;> ring

theorem rawMul_comm (a b : RationalCoefficient) : a.rawMul b = b.rawMul a := by
  apply coefficient_ext <;> simp only [RationalCoefficient.rawMul] <;> ring

@[simp] theorem rawOne_mul (a : RationalCoefficient) : RationalCoefficient.rawOne.rawMul a = a := by
  apply coefficient_ext <;> simp [RationalCoefficient.rawOne, RationalCoefficient.rawMul]

@[simp] theorem rawMul_one (a : RationalCoefficient) : a.rawMul RationalCoefficient.rawOne = a := by
  rw [rawMul_comm, rawOne_mul]

theorem rawAdd_assoc (a b c : RationalCoefficient) :
    (a.rawAdd b).rawAdd c = a.rawAdd (b.rawAdd c) := by
  apply coefficient_ext <;> simp only [RationalCoefficient.rawAdd, Nat.cast_mul] <;> ring

theorem rawAdd_comm (a b : RationalCoefficient) : a.rawAdd b = b.rawAdd a := by
  apply coefficient_ext <;> simp only [RationalCoefficient.rawAdd] <;> ring

@[simp] theorem rawZero_add (a : RationalCoefficient) : RationalCoefficient.rawZero.rawAdd a = a := by
  apply coefficient_ext <;> simp [RationalCoefficient.rawZero, RationalCoefficient.rawAdd]

@[simp] theorem rawAdd_zero (a : RationalCoefficient) : a.rawAdd RationalCoefficient.rawZero = a := by
  rw [rawAdd_comm, rawZero_add]

theorem rawMonomial_fold_general {X : Type} (assignment : X → RationalCoefficient)
    (xs : List X) (s : RationalCoefficient) :
    FoldMachine.fold (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2)
      (xs.map assignment) s = (rawMonomialValue assignment xs).rawMul s := by
  induction xs generalizing s with
  | nil => simp [rawMonomialValue]
  | cons x xs ih =>
    simp only [List.map_cons, FoldMachine.fold_cons, rawMonomialValue, ih]
    rw [← rawMul_assoc, rawMul_comm (rawMonomialValue assignment xs) (assignment x)]

theorem rawMonomial_fold {X : Type} (assignment : X → RationalCoefficient) (xs : List X) :
    FoldMachine.fold (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2)
      (xs.map assignment) .rawOne = rawMonomialValue assignment xs := by
  simpa only [rawMul_one] using rawMonomial_fold_general assignment xs .rawOne

theorem rawTermSum_fold_general {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (terms : List (Term X d)) (s : RationalCoefficient) :
    FoldMachine.fold (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2)
      (terms.map (fun t => t.rawValue assignment)) s = (rawTermSum assignment terms).rawAdd s := by
  induction terms generalizing s with
  | nil => simp [rawTermSum]
  | cons t terms ih =>
    simp only [List.map_cons, FoldMachine.fold_cons, rawTermSum, ih]
    rw [← rawAdd_assoc, rawAdd_comm (rawTermSum assignment terms) (t.rawValue assignment)]

theorem rawTermSum_fold {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (terms : List (Term X d)) :
    FoldMachine.fold (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2)
      (terms.map (fun t => t.rawValue assignment)) .rawZero = rawTermSum assignment terms := by
  simpa only [rawAdd_zero] using rawTermSum_fold_general assignment terms .rawZero

theorem sparseRawValue_fold {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (polynomial : SparsePolynomial X d) :
    FoldMachine.fold (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2)
      (polynomial.terms.map (fun t => t.rawValue assignment)) .rawZero = polynomial.rawValue assignment :=
  rawTermSum_fold assignment polynomial.terms

end ImpDichotomy.Complexity.RawFractionFoldMachine
