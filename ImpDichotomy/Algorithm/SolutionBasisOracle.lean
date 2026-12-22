import ImpDichotomy.Algorithm.OutsideWitness
import ImpDichotomy.Algorithm.PinnedInstance
import ImpDichotomy.Separation

/-!
# Actual solution bases from pinned polynomial-membership queries

Each rational kernel row is interpreted as an exact degree-at-most-`d`
polynomial in the original variables. Negating membership for the actual pinned
instance gives the pinned nonzero-evaluation oracle required by the verified
outside-witness and greedy basis programs.

The membership oracle remains supplied data. The adapters use the existing
noncomputable monomial numbering and polynomial constructor; specifying their
executable representations and proving binary machine time remain separate.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.LinearAlgebra ImpDichotomy.Reconstruction

variable {X D : Type} [Fintype X]

/-- Interpret a row functional on the flattened numerical evaluation space as
a polynomial in the original variables, with the same total-degree bound. -/
noncomputable def kernelRowPolynomial (d : ℕ)
    (q : Row ((Fintype.card X + d).choose d)) : MvPolynomial X ℚ :=
  polynomialOfFunctional d ((rowDotForm _ q).comp (numericalCoordinatesEquiv X d).toLinearMap)

theorem kernelRowPolynomial_totalDegree_le (d : ℕ)
    (q : Row ((Fintype.card X + d).choose d)) :
    (kernelRowPolynomial d q).totalDegree ≤ d :=
  polynomialOfFunctional_totalDegree_le d _

@[simp]
theorem evaluate_kernelRowPolynomial (d : ℕ)
    (q : Row ((Fintype.card X + d).choose d)) (label : D → ℚ) (φ : X → D) :
    evaluate label φ (kernelRowPolynomial d q) = rowDot q (finiteSolutionEvaluation d label φ) := by
  rw [evaluate, kernelRowPolynomial, polynomialOfFunctional_eval]
  rfl

variable [Fintype D] {Γ : Language D}

/-- The precise family of actual singleton-expanded instances queried here. -/
def PinnedMembershipOracleCorrect (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool) : Prop :=
  ∀ pins f, f.totalDegree ≤ d →
    (membershipOracle (pinnedInstance P pins) f = true ↔
      f ∈ (pinnedInstance P pins).vanishingIdeal label)

noncomputable def pinnedRowNonzeroOracle (d : ℕ) (P : Instance Γ X)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool) :
    Row ((Fintype.card X + d).choose d) → List (X × D) → Bool :=
  fun q pins => !(membershipOracle (pinnedInstance P pins) (kernelRowPolynomial d q))

theorem pinnedRowNonzeroOracle_correct (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool)
    (hmember : PinnedMembershipOracleCorrect d P label membershipOracle) :
    ∀ q pins, pinnedRowNonzeroOracle d P membershipOracle q pins = true ↔
      HasPinnedWitness {φ ∈ P.Solutions | rowDot q (finiteSolutionEvaluation d label φ) ≠ 0} pins := by
  intro q pins
  rw [pinnedRowNonzeroOracle, Bool.not_eq_true_eq_eq_false, ← Bool.eq_false_eq_not_eq_true]
  rw [hmember pins (kernelRowPolynomial d q) (kernelRowPolynomial_totalDegree_le d q),
    pinnedInstance_vanishingIdeal, not_mem_pinnedVanishingIdeal_iff]
  simp only [evaluate_kernelRowPolynomial]

variable [DecidableEq X]

noncomputable def solutionBasisMembershipFinder (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (default : D) (vars : List X)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool) : List (X → D) → Option (X → D) :=
  outsideFinder (finiteSolutionEvaluation d label) alphabet default vars
    (pinnedRowNonzeroOracle d P membershipOracle)

theorem solutionBasisMembershipFinder_correct (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool)
    (hmember : PinnedMembershipOracleCorrect d P label membershipOracle) :
    OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions
      (solutionBasisMembershipFinder d P label alphabet default vars membershipOracle) :=
  outsideFinder_correct (finiteSolutionEvaluation d label) P.Solutions alphabet hall default vars hvars
    (pinnedRowNonzeroOracle d P membershipOracle)
    (pinnedRowNonzeroOracle_correct d P label membershipOracle hmember)

/-- A supplied membership oracle on actual pinned instances now suffices for
the complete actual-solution basis program. -/
noncomputable def solutionBasisFromMembershipOracle (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (default : D) (vars : List X)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool) : SolutionBasisResult (X → D) :=
  cspSolutionBasisSearch d (solutionBasisMembershipFinder d P label alphabet default vars membershipOracle)

theorem solutionBasisFromMembershipOracle_correct (d : ℕ) (P : Instance Γ X) (label : D → ℚ)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool)
    (hmember : PinnedMembershipOracleCorrect d P label membershipOracle) :
    let out := solutionBasisFromMembershipOracle d P label alphabet default vars membershipOracle
    (∀ φ ∈ out.assignments, φ ∈ P.Solutions) ∧
      LinearIndependent ℚ (fun i : Fin out.assignments.length =>
        evaluationVector d label (out.assignments.get i)) ∧
      Submodule.span ℚ (Set.range (fun i : Fin out.assignments.length =>
        evaluationVector d label (out.assignments.get i))) = numericalSpan d label P.Solutions ∧
      out.assignments.length ≤ (Fintype.card X + d).choose d ∧
      out.oracleCalls ≤ (Fintype.card X + d).choose d := by
  let finder := solutionBasisMembershipFinder d P label alphabet default vars membershipOracle
  have hfind : OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions finder :=
    solutionBasisMembershipFinder_correct d P label alphabet hall default vars hvars membershipOracle hmember
  exact ⟨cspSolutionBasisSearch_sound d label P finder hfind,
    cspSolutionBasisSearch_linearlyIndependent d label P finder hfind,
    cspSolutionBasisSearch_span d label P finder hfind,
    cspSolutionBasisSearch_length_le d label P finder hfind,
    cspSolutionBasisSearch_calls_le d finder⟩

/-- At most the binomial number of outside-finder invocations; each finder
can make several polynomial-membership queries, bounded separately below. -/
theorem solutionBasisFromMembershipOracle_finderCalls_le (d : ℕ) (P : Instance Γ X)
    (label : D → ℚ) (alphabet : List D) (default : D) (vars : List X)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool) :
    (solutionBasisFromMembershipOracle d P label alphabet default vars membershipOracle).oracleCalls ≤
      (Fintype.card X + d).choose d :=
  cspSolutionBasisSearch_calls_le d _

/-- One invocation of the concrete finder makes at most this many membership
queries: a kernel-row scan followed by fixed-polynomial pinning. -/
theorem solutionBasisMembershipFinder_membershipCalls_le (d : ℕ) (P : Instance Γ X)
    (label : D → ℚ) (alphabet : List D) (default : D) (vars : List X)
    (membershipOracle : Instance (Reduction.partialSingletonExpansion Γ Finset.univ) X →
      MvPolynomial X ℚ → Bool) (selected : List (X → D)) :
    (outsideWitnessSearch (finiteSolutionEvaluation d label) alphabet default vars
      (pinnedRowNonzeroOracle d P membershipOracle) selected).2 ≤
      (Fintype.card X + d).choose d + (vars.length * alphabet.length + 1) :=
  outsideWitnessSearch_calls_le _ alphabet default vars _ selected

end ImpDichotomy.Algorithm
