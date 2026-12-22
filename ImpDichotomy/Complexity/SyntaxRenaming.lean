import ImpDichotomy.Complexity.Syntax

/-! # Variable renaming in the actual sparse polynomial syntax -/

namespace ImpDichotomy.Complexity

variable {X Y : Type} {d : ℕ}

def Term.renameVariables (ρ : X → Y) (t : Term X d) : Term Y d where
  coefficient := t.coefficient
  factors := t.factors.map ρ
  degree_le := by simpa only [List.length_map] using t.degree_le

def SparsePolynomial.renameVariables (ρ : X → Y) (f : SparsePolynomial X d) : SparsePolynomial Y d :=
  ⟨f.terms.map (Term.renameVariables ρ)⟩

theorem monomialValue_map (ρ : X → Y) (assignment : Y → ℚ) (factors : List X) :
    monomialValue assignment (factors.map ρ) = monomialValue (assignment ∘ ρ) factors := by
  induction factors with
  | nil => rfl
  | cons x factors ih => simp only [List.map_cons, monomialValue, ih, Function.comp_apply]

@[simp] theorem Term.value_renameVariables (ρ : X → Y) (t : Term X d) (assignment : Y → ℚ) :
    (t.renameVariables ρ).value assignment = t.value (assignment ∘ ρ) := by
  simp only [Term.value, Term.renameVariables, monomialValue_map]

@[simp] theorem SparsePolynomial.value_renameVariables (ρ : X → Y) (f : SparsePolynomial X d)
    (assignment : Y → ℚ) :
    (f.renameVariables ρ).value assignment = f.value (assignment ∘ ρ) := by
  simp only [SparsePolynomial.value, SparsePolynomial.renameVariables, List.map_map,
    Function.comp_def, Term.value_renameVariables]

theorem monomialPolynomial_map (ρ : X → Y) (factors : List X) :
    monomialPolynomial (factors.map ρ) = MvPolynomial.rename ρ (monomialPolynomial factors) := by
  induction factors with
  | nil => simp [monomialPolynomial]
  | cons x factors ih => simp [monomialPolynomial, ih]

@[simp] theorem Term.toMvPolynomial_renameVariables (ρ : X → Y) (t : Term X d) :
    (t.renameVariables ρ).toMvPolynomial = MvPolynomial.rename ρ t.toMvPolynomial := by
  simp [Term.toMvPolynomial, Term.renameVariables, monomialPolynomial_map]

@[simp] theorem SparsePolynomial.toMvPolynomial_renameVariables (ρ : X → Y) (f : SparsePolynomial X d) :
    (f.renameVariables ρ).toMvPolynomial = MvPolynomial.rename ρ f.toMvPolynomial := by
  rcases f with ⟨terms⟩
  induction terms with
  | nil => simp [SparsePolynomial.toMvPolynomial, SparsePolynomial.renameVariables]
  | cons t terms ih =>
    simpa [SparsePolynomial.toMvPolynomial, SparsePolynomial.renameVariables] using
      congrArg (fun p => (t.renameVariables ρ).toMvPolynomial + p) ih

@[simp] theorem SparsePolynomial.renameVariables_terms_length (ρ : X → Y) (f : SparsePolynomial X d) :
    (f.renameVariables ρ).terms.length = f.terms.length := by
  simp only [SparsePolynomial.renameVariables, List.length_map]

end ImpDichotomy.Complexity
