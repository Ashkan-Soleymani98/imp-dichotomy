import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Degree-preserving lifting and the pin-recovery query

Lemma 5.1 of *A Dichotomy Theorem for CSP-Based Ideal Membership* transfers a
fixed identity on canonical domain variables to any set of instance variables.
The substitution is `MvPolynomial.rename`: it identifies variables without
increasing total degree. The same substitution constructs the query in the
hardness reduction.

The maps in this file need not preserve any relations. Their endomorphism and
coverage properties enter later, when the evaluation identity is applied to
solutions of a CSP instance.
-/

namespace ImpDichotomy

open scoped BigOperators

section Lifting

variable {D E X : Type*} [Fintype E]

/-- A fixed weighted evaluation identity on canonical variables indexed by `D`.
In the paper `labels` is the rational encoding of the domain and `maps` lists
the covered endomorphisms. -/
def CanonicalEvaluationIdentity
    (d : ℕ) (labels : D → ℚ) (maps : E → D → D) (weights : E → ℚ) : Prop :=
  ∀ q : MvPolynomial D ℚ, q.totalDegree ≤ d →
    MvPolynomial.eval labels q =
      ∑ i : E, weights i * MvPolynomial.eval (labels ∘ maps i) q

/-- Lemma 5.1: one canonical identity gives the same weighted identity on an
arbitrary set of variables, with the same degree bound and coefficients. -/
theorem canonical_evaluation_identity_lifts
    (d : ℕ) (labels : D → ℚ) (maps : E → D → D) (weights : E → ℚ)
    (hcanonical : CanonicalEvaluationIdentity d labels maps weights)
    (φ : X → D) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    MvPolynomial.eval (labels ∘ φ) f =
      ∑ i : E, weights i * MvPolynomial.eval (labels ∘ (maps i ∘ φ)) f := by
  have hdegree : (MvPolynomial.rename φ f).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le φ f).trans hf
  have h := hcanonical (MvPolynomial.rename φ f) hdegree
  simpa only [MvPolynomial.eval_rename, Function.comp_assoc] using h

end Lifting

section RecoveryQuery

variable {D : Type*}

/-- The query `G(Z) = F((z_{e(a)})_a)` from the pin-recovery reduction. -/
noncomputable def pinRecoveryQuery (e : D → D) (F : MvPolynomial D ℚ) : MvPolynomial D ℚ :=
  MvPolynomial.rename e F

/-- Query evaluation is postcomposition: `G(h) = F(h ∘ e)`. -/
theorem eval_pinRecoveryQuery
    (e : D → D) (F : MvPolynomial D ℚ) (h : D → ℚ) :
    MvPolynomial.eval h (pinRecoveryQuery e F) = MvPolynomial.eval (h ∘ e) F := by
  exact MvPolynomial.eval_rename e h F

/-- Identifying variables in the query cannot increase its total degree. -/
theorem pinRecoveryQuery_totalDegree_le
    (e : D → D) (F : MvPolynomial D ℚ) :
    (pinRecoveryQuery e F).totalDegree ≤ F.totalDegree := by
  exact MvPolynomial.totalDegree_rename_le e F

/-- In particular, the hardness-reduction query retains the prescribed bound. -/
theorem pinRecoveryQuery_totalDegree_le_bound
    (e : D → D) (F : MvPolynomial D ℚ) (d : ℕ) (hF : F.totalDegree ≤ d) :
    (pinRecoveryQuery e F).totalDegree ≤ d :=
  (pinRecoveryQuery_totalDegree_le e F).trans hF

end RecoveryQuery

end ImpDichotomy
