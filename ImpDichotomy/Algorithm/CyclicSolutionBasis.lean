import ImpDichotomy.Algorithm.SolutionBasisOracle
import ImpDichotomy.Algorithm.RankMembership
import ImpDichotomy.Algebra.SingletonExpansion

/-!
# Actual solution bases under a prime cyclic polymorphism

The explicit component-equation rank test realizes every polynomial-membership
query on the actual singleton-expanded pinned instances. Consequently the whole
solution-basis construction is mathematically correct under an actual preserving
prime-arity cyclic idempotent operation, with no supplied membership-oracle premise.

This completes a mathematical construction pipeline. Actual solution projections
in the component equations and the finite monomial numbering remain
noncomputable. No efficient implementation or binary machine running time is
asserted by this file. Finder-invocation and rank-query counts are stated
separately from the cost of constructing and executing those queries.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra

variable {X D : Type} [Fintype X] [Fintype D] {Γ : Language D}

/-- Totalize the actual rank-test membership oracle by rejecting queries above
the degree bound. The operation is used only in its correctness proof. -/
noncomputable def singletonRankMembershipOracle (d : ℕ) (Γ : Language D) (label : D → ℚ) :
    Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool := by
  classical
  exact fun P f => if hf : f.totalDegree ≤ d then explicitRankMembershipCheck d P label f hf else false

theorem singletonRankMembershipOracle_eq_true_iff {p : ℕ} [Fact p.Prime]
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t)
    (P : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X)
    (label : D → ℚ) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    singletonRankMembershipOracle d Γ label P f = true ↔ f ∈ P.vanishingIdeal label := by
  classical
  rw [singletonRankMembershipOracle, dif_pos hf]
  have hexp : Preserves (Reduction.partialSingletonExpansion Γ Finset.univ) t :=
    (Reduction.preserves_fullSingletonExpansion_iff Γ t).mpr ⟨ht, hidem⟩
  exact explicitRankMembershipCheck_eq_true_iff d t hcyc hidem hexp P label f hf

theorem singletonRankMembershipOracle_pinned_correct {p : ℕ} [Fact p.Prime]
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t)
    (P : Instance Γ X) (label : D → ℚ) :
    PinnedMembershipOracleCorrect d P label (singletonRankMembershipOracle d Γ label) := by
  intro pins f hf
  exact singletonRankMembershipOracle_eq_true_iff d t hcyc hidem ht
    (pinnedInstance P pins) label f hf

variable [DecidableEq X]

/-- The complete basis construction with the actual component-equation rank
oracle substituted for every polynomial-membership query. -/
noncomputable def cyclicSolutionBasis (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (default : D) (vars : List X) : SolutionBasisResult (X → D) :=
  solutionBasisFromMembershipOracle d P label alphabet default vars
    (singletonRankMembershipOracle d Γ label)

theorem cyclicSolutionBasis_correct {p : ℕ} [Fact p.Prime]
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t)
    (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (vars : List X) (hvars : ∀ x : X, x ∈ vars) :
    let out := cyclicSolutionBasis d P label alphabet default vars
    (∀ φ ∈ out.assignments, φ ∈ P.Solutions) ∧
      LinearIndependent ℚ (fun i : Fin out.assignments.length =>
        evaluationVector d label (out.assignments.get i)) ∧
      Submodule.span ℚ (Set.range (fun i : Fin out.assignments.length =>
        evaluationVector d label (out.assignments.get i))) = numericalSpan d label P.Solutions ∧
      out.assignments.length ≤ (Fintype.card X + d).choose d ∧
      out.oracleCalls ≤ (Fintype.card X + d).choose d :=
  solutionBasisFromMembershipOracle_correct d P label alphabet hall default vars hvars
    (singletonRankMembershipOracle d Γ label)
    (singletonRankMembershipOracle_pinned_correct d t hcyc hidem ht P label)

/-- The binomial bound counts outside-finder invocations, including the final
unsuccessful invocation when the loop stops before reaching full dimension. -/
theorem cyclicSolutionBasis_finderCalls_le (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (default : D) (vars : List X) :
    (cyclicSolutionBasis d P label alphabet default vars).oracleCalls ≤
      (Fintype.card X + d).choose d :=
  solutionBasisFromMembershipOracle_finderCalls_le d P label alphabet default vars _

/-- Each finder invocation makes a bounded number of actual rank-test queries;
this bound does not measure the cost of constructing their component systems. -/
theorem cyclicSolutionBasisFinder_rankCalls_le (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (default : D) (vars : List X) (selected : List (X → D)) :
    (outsideWitnessSearch (finiteSolutionEvaluation d label) alphabet default vars
      (pinnedRowNonzeroOracle d P (singletonRankMembershipOracle d Γ label)) selected).2 ≤
      (Fintype.card X + d).choose d + (vars.length * alphabet.length + 1) :=
  solutionBasisMembershipFinder_membershipCalls_le d P label alphabet default vars _ selected

end ImpDichotomy.Algorithm
