import ImpDichotomy.Semantics

/-!
# Explicit sparse polynomial syntax

Coefficients retain a signed numerator and a positive denominator, intended for
binary encoding. Monomials explicitly list their variable factors, including
repetitions. This file proves semantic and degree correctness, not running time.
-/

namespace ImpDichotomy.Complexity

structure RationalCoefficient where
  numerator : ℤ
  denominator : ℕ
  denominator_pos : 0 < denominator
  deriving DecidableEq

def RationalCoefficient.value (c : RationalCoefficient) : ℚ :=
  (c.numerator : ℚ) / (c.denominator : ℚ)

/-- Every rational coefficient has an exact presentation in the explicit syntax. -/
def RationalCoefficient.ofRat (a : ℚ) : RationalCoefficient :=
  ⟨a.num, a.den, a.pos⟩

@[simp]
theorem RationalCoefficient.value_ofRat (a : ℚ) : (ofRat a).value = a := by
  exact a.num_div_den

def monomialValue {X : Type} (assignment : X → ℚ) : List X → ℚ
  | [] => 1
  | x :: xs => assignment x * monomialValue assignment xs

noncomputable def monomialPolynomial {X : Type} : List X → MvPolynomial X ℚ
  | [] => 1
  | x :: xs => MvPolynomial.X x * monomialPolynomial xs

@[simp]
theorem eval_monomialPolynomial {X : Type} (assignment : X → ℚ) (xs : List X) :
    MvPolynomial.eval assignment (monomialPolynomial xs) =
      monomialValue assignment xs := by
  induction xs with
  | nil => simp [monomialPolynomial, monomialValue]
  | cons x xs ih => simp [monomialPolynomial, monomialValue, ih]

theorem totalDegree_monomialPolynomial_le {X : Type} (xs : List X) :
    (monomialPolynomial xs).totalDegree ≤ xs.length := by
  induction xs with
  | nil => simp [monomialPolynomial]
  | cons x xs ih =>
      calc
        (monomialPolynomial (x :: xs)).totalDegree ≤
            (MvPolynomial.X x : MvPolynomial X ℚ).totalDegree +
              (monomialPolynomial xs).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + xs.length := by simpa using Nat.add_le_add_left ih 1
        _ = (x :: xs).length := by simp [Nat.add_comm]

structure Term (X : Type) (d : ℕ) where
  coefficient : RationalCoefficient
  factors : List X
  degree_le : factors.length ≤ d

def Term.value {X : Type} {d : ℕ} (t : Term X d) (assignment : X → ℚ) : ℚ :=
  t.coefficient.value * monomialValue assignment t.factors

noncomputable def Term.toMvPolynomial {X : Type} {d : ℕ} (t : Term X d) :
    MvPolynomial X ℚ :=
  MvPolynomial.C t.coefficient.value * monomialPolynomial t.factors

@[simp]
theorem Term.eval_toMvPolynomial {X : Type} {d : ℕ}
    (t : Term X d) (assignment : X → ℚ) :
    MvPolynomial.eval assignment t.toMvPolynomial = t.value assignment := by
  simp [Term.toMvPolynomial, Term.value]

theorem Term.totalDegree_toMvPolynomial_le {X : Type} {d : ℕ} (t : Term X d) :
    t.toMvPolynomial.totalDegree ≤ d := by
  calc
    t.toMvPolynomial.totalDegree ≤
        (MvPolynomial.C t.coefficient.value : MvPolynomial X ℚ).totalDegree +
          (monomialPolynomial t.factors).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (monomialPolynomial t.factors).totalDegree := by simp
    _ ≤ t.factors.length := totalDegree_monomialPolynomial_le _
    _ ≤ d := t.degree_le

/-- Duplicate and zero terms are allowed; evaluation needs no normalization oracle. -/
structure SparsePolynomial (X : Type) (d : ℕ) where
  terms : List (Term X d)

def SparsePolynomial.value {X : Type} {d : ℕ} (f : SparsePolynomial X d)
    (assignment : X → ℚ) : ℚ :=
  (f.terms.map fun t => t.value assignment).sum

noncomputable def SparsePolynomial.toMvPolynomial {X : Type} {d : ℕ}
    (f : SparsePolynomial X d) : MvPolynomial X ℚ :=
  (f.terms.map Term.toMvPolynomial).sum

@[simp]
theorem SparsePolynomial.eval_toMvPolynomial {X : Type} {d : ℕ}
    (f : SparsePolynomial X d) (assignment : X → ℚ) :
    MvPolynomial.eval assignment f.toMvPolynomial = f.value assignment := by
  rcases f with ⟨terms⟩
  induction terms with
  | nil => simp [SparsePolynomial.toMvPolynomial, SparsePolynomial.value]
  | cons t ts ih =>
      simpa [SparsePolynomial.toMvPolynomial, SparsePolynomial.value] using
        congrArg (fun q => t.value assignment + q) ih

theorem SparsePolynomial.totalDegree_toMvPolynomial_le {X : Type} {d : ℕ}
    (f : SparsePolynomial X d) : f.toMvPolynomial.totalDegree ≤ d := by
  rcases f with ⟨terms⟩
  induction terms with
  | nil => simp [SparsePolynomial.toMvPolynomial]
  | cons t ts ih =>
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (Term.totalDegree_toMvPolynomial_le t) ih)

/-- Each declaration contributes one explicit variable slot. Variable positions,
scopes, and monomials refer to this same list. The count is not a binary natural
that could encode exponentially many isolated variables. -/
structure Input {D : Type} (Γ : Language D) (d : ℕ) where
  declarations : List Unit
  constraints : List (Constraint Γ (Fin declarations.length))
  polynomial : SparsePolynomial (Fin declarations.length) d

def Input.instance {D : Type} {Γ : Language D} {d : ℕ} (q : Input Γ d) :
    Instance Γ (Fin q.declarations.length) :=
  ⟨q.constraints⟩

end ImpDichotomy.Complexity
