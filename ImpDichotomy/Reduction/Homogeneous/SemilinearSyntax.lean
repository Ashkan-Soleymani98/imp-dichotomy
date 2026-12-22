import ImpDichotomy.Semantics

/-! # Rational semilinear relations for Supplement E

These relations have the infinite carrier Q. Their formula syntax consists
of finite Boolean combinations of rational affine equalities/inequalities;
it is separate from the paper's finite-table CSP languages.
-/

namespace ImpDichotomy.Reduction.Homogeneous

open scoped BigOperators

inductive AffineExpr (n : ℕ) where
  | constant : ℚ → AffineExpr n
  | var : Fin n → AffineExpr n
  | add : AffineExpr n → AffineExpr n → AffineExpr n
  | scale : ℚ → AffineExpr n → AffineExpr n
  deriving DecidableEq, Repr

def AffineExpr.eval {n : ℕ} : AffineExpr n → (Fin n → ℚ) → ℚ
  | .constant c,_ => c
  | .var i,x => x i
  | .add a b,x => a.eval x+b.eval x
  | .scale c a,x => c*a.eval x

theorem AffineExpr.affine_form {n : ℕ} (e : AffineExpr n) :
    ∃ c : ℚ,∃ a : Fin n → ℚ,∀ x,e.eval x=c+∑ i,a i*x i := by
  classical
  induction e with
  | constant c => exact ⟨c,fun _ => 0,by simp [AffineExpr.eval]⟩
  | var i =>
    refine ⟨0,Pi.single i 1,?_⟩
    intro x
    simp [AffineExpr.eval,Pi.single_apply]
  | add e f ih₁ ih₂ =>
    obtain ⟨c,a,ha⟩ := ih₁
    obtain ⟨c',a',ha'⟩ := ih₂
    refine ⟨c+c',fun i => a i+a' i,?_⟩
    intro x
    simp only [AffineExpr.eval,ha,ha',add_mul,Finset.sum_add_distrib]
    ring
  | scale c e ih =>
    obtain ⟨b,a,ha⟩ := ih
    refine ⟨c*b,fun i => c*a i,?_⟩
    intro x
    simp only [AffineExpr.eval,ha,mul_add,Finset.mul_sum,mul_assoc]

inductive Formula (n : ℕ) where
  | truth : Formula n
  | falsity : Formula n
  | equal : AffineExpr n → AffineExpr n → Formula n
  | less : AffineExpr n → AffineExpr n → Formula n
  | conj : Formula n → Formula n → Formula n
  | disj : Formula n → Formula n → Formula n
  | neg : Formula n → Formula n
  deriving DecidableEq, Repr

def Formula.Holds {n : ℕ} : Formula n → (Fin n → ℚ) → Prop
  | .truth,_ => True
  | .falsity,_ => False
  | .equal e f,x => e.eval x=f.eval x
  | .less e f,x => e.eval x<f.eval x
  | .conj f g,x => f.Holds x ∧ g.Holds x
  | .disj f g,x => f.Holds x ∨ g.Holds x
  | .neg f,x => ¬f.Holds x

def Formula.all {n : ℕ} (fs : List (Formula n)) : Formula n := fs.foldr Formula.conj .truth
def Formula.any {n : ℕ} (fs : List (Formula n)) : Formula n := fs.foldr Formula.disj .falsity

theorem Formula.holds_all {n : ℕ} (fs : List (Formula n)) (x : Fin n → ℚ) :
    (Formula.all fs).Holds x ↔ ∀ f∈fs,f.Holds x := by
  induction fs with
  | nil => simp [Formula.all,Formula.Holds]
  | cons f fs ih => simpa [Formula.all,Formula.Holds] using and_congr Iff.rfl ih

theorem Formula.holds_any {n : ℕ} (fs : List (Formula n)) (x : Fin n → ℚ) :
    (Formula.any fs).Holds x ↔ ∃ f∈fs,f.Holds x := by
  induction fs with
  | nil => simp [Formula.any,Formula.Holds]
  | cons f fs ih => simpa [Formula.any,Formula.Holds] using or_congr Iff.rfl ih

def IsSemilinear {n : ℕ} (R : Set (Fin n → ℚ)) : Prop :=
  ∃ f : Formula n,∀ x,x∈R ↔ f.Holds x

structure RationalLanguage where
  relationCount : ℕ
  arity : Fin relationCount → ℕ
  table : ∀ r,Set (Fin (arity r) → ℚ)
  semilinear : ∀ r,IsSemilinear (table r)

structure RationalConstraint (Λ : RationalLanguage) (X : Type) where
  symbol : Fin Λ.relationCount
  scope : Fin (Λ.arity symbol) → X

structure RationalInstance (Λ : RationalLanguage) (X : Type) where
  constraints : List (RationalConstraint Λ X)

def RationalInstance.Solutions {Λ : RationalLanguage} {X : Type}
    (P : RationalInstance Λ X) : Set (X → ℚ) :=
  {φ | ∀ c∈P.constraints,(φ ∘ c.scope)∈Λ.table c.symbol}

end ImpDichotomy.Reduction.Homogeneous
