import ImpDichotomy.Semantics

/-!
# The exact finite-span criterion

This file defines the paper's polymorphisms, Taylor covers, bounded-degree
evaluation vectors, and span condition. It does not assert the complexity dichotomy.
An idempotent polymorphism of an induced language is exactly a polymorphism of its
singleton expansion; we use that equivalent formulation when defining covers.
-/

namespace ImpDichotomy

variable {D : Type}

def Preserves (Γ : Language D) {k : ℕ} (t : (Fin k → D) → D) : Prop :=
  ∀ (r : Fin Γ.relationCount) (a : Fin k → Fin (Γ.arity r) → D),
    (∀ j, a j ∈ Γ.table r) →
      (fun i => t (fun j => a j i)) ∈ Γ.table r

def IsIdempotent {k : ℕ} (t : (Fin k → D) → D) : Prop :=
  ∀ a, t (fun _ => a) = a

/-- Taylor identities use two words in formal symbols `x,y`, differing in each
specified position. The arity is separately required to be positive. -/
def IsTaylor {k : ℕ} (t : (Fin k → D) → D) : Prop :=
  IsIdempotent t ∧ ∀ i : Fin k,
    ∃ u v : Fin k → Bool, u i = false ∧ v i = true ∧
      ∀ x y : D,
        t (fun j => if u j then y else x) =
        t (fun j => if v j then y else x)

def HasTaylor (Γ : Language D) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ t : (Fin k → D) → D, Preserves Γ t ∧ IsTaylor t

/-- Restrict each named table to a subdomain, retaining the relation names. -/
noncomputable def Language.induced [Fintype D] (Γ : Language D) (A : Finset D) :
    Language A := by
  classical
  exact {
    relationCount := Γ.relationCount
    arity := Γ.arity
    table := fun r => Finset.univ.filter
      (fun a : Fin (Γ.arity r) → A => (fun i => (a i).val) ∈ Γ.table r)
  }

def IsTaylorSubdomain [Fintype D] (Γ : Language D) (A : Finset D) : Prop :=
  A.Nonempty ∧ HasTaylor (Γ.induced A)

/-- A cover may strictly contain the image. -/
def Covered [Fintype D] (Γ : Language D) (e : endomorphisms Γ) : Prop :=
  ∃ A : Finset D, IsTaylorSubdomain Γ A ∧ ∀ a : D, e.val a ∈ A

/-- Exponent vectors of total degree at most `d`, including the zero vector. -/
def BoundedMonomial (X : Type) (d : ℕ) :=
  {α : X →₀ ℕ // α.sum (fun _ k => k) ≤ d}

noncomputable def evaluationVector {X : Type} (d : ℕ) (label : D → ℚ)
    (φ : X → D) : BoundedMonomial X d → ℚ :=
  fun α => α.val.prod (fun x k => label (φ x) ^ k)

noncomputable def coveredEvaluationSpace [Fintype D] (Γ : Language D)
    (d : ℕ) (label : D → ℚ) : Submodule ℚ (BoundedMonomial D d → ℚ) :=
  Submodule.span ℚ
    {v | ∃ e : endomorphisms Γ, Covered Γ e ∧
      evaluationVector d label e.val = v}

/-- The algebraic condition in Theorem 1.1. For the paper, `D` is nonempty and
finite and `label` is injective; these are assumptions on the eventual theorem. -/
def SpanCondition [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ) : Prop :=
  evaluationVector d label id ∈ coveredEvaluationSpace Γ d label

end ImpDichotomy
