import ImpDichotomy.Complexity.MachineScopedSolverUnrolling
import ImpDichotomy.Complexity.InitialScopedInstanceCorrectness
import ImpDichotomy.Complexity.CSPInputLanguage

/-!
# All-word binary entry point for an actually compiled finite-depth layer

The exact existing parser validates names, arities, repeated scopes,
nullaries and unused declarations. Malformed bytes return false. The
finite-depth solver is compiled by ordinary TM2 composition after parsing.
The remaining semantic premise is explicitly the local correctness proof
of the concrete program layer, not an assumed CSP decider.
-/

namespace ImpDichotomy.Complexity.FiniteCSPBinaryCompiler

open Turing Computability MachineComposition Algebra ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def decide (Γ : Language D) (layer : Layer D) (bits : Bits) : Bool :=
  let parsed := InitialScopedInstanceMachine.parse Γ 0 bits
  if parsed.1 then solve (CSP.maxLanguageArity Γ) layer parsed.2 else false

noncomputable def compiled (Γ : Language D) (layer : Layer D) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (decide Γ layer) := by
  have hp := InitialScopedInstanceMachine.computableInPolyTime Γ 0
  have hv := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ScopedInstanceMachine.encoding (D := D)))
  have hi := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ScopedInstanceMachine.encoding (D := D)))
  have hy := MachineComposition.comp hi (compiledSolver (CSP.maxLanguageArity Γ) layer)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding finEncodingBoolBool false hv hy
    (constantEncodedComputableInPolyTime bitsEncoding finEncodingBoolBool false)

theorem scopedFull_solutions_nonempty_iff {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) :
    (CSP.scopedInstanceOf P CSP.fullDomains).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨φ,rfl⟩ := (CSP.allVariablesAssignmentEquiv P CSP.fullDomains).surjective a
    exact ⟨φ,((CSP.scopedInstanceOf_solution_iff P CSP.fullDomains φ).mp ha).1⟩
  · rintro ⟨φ,hφ⟩
    exact ⟨CSP.allVariablesAssignment P CSP.fullDomains φ,
      (CSP.scopedInstanceOf_solution_iff P CSP.fullDomains φ).mpr
        ⟨hφ,fun _ => Finset.mem_univ _⟩⟩

theorem scopedFull_good {Γ : Language D} (w : (Fin m→D)→D) (hΓ : Preserves Γ w)
    {n : ℕ} (P : Instance Γ (Fin n)) :
    Good w (CSP.maxLanguageArity Γ) (CSP.scopedInstanceOf P CSP.fullDomains) := by
  refine ⟨CSP.scopedInstanceOf_boundedArity P CSP.fullDomains,fun _ _ _ => Finset.mem_univ _,?_⟩
  intro c hc
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hc
  exact CSP.scopedConstraintOf_closed hΓ old

theorem decide_correct (Γ : Language D) (w : (Fin m→D)→D) (hΓ : Preserves Γ w)
    (layer : Layer D) (hstep : LayerCorrect w (CSP.maxLanguageArity Γ) layer) (bits : Bits) :
    decide Γ layer bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage Γ := by
  cases hq : (BinaryInput.inputCodec Γ 0).decode bits with
  | none =>
      simp only [decide,InitialScopedInstanceMachine.parse_invalid Γ 0 bits hq,
        Bool.false_eq_true,if_false]
      simp [CSPBinary.satisfiabilityLanguage,hq]
  | some q =>
      obtain ⟨hvalid,hrep⟩ := InitialScopedInstanceMachine.parse_success_represents bits q hq
      simp only [decide,hvalid,if_true]
      rw [solve_correct w layer hstep _ _ (scopedFull_good w hΓ q.instance) hrep,
        scopedFull_solutions_nonempty_iff]
      simp [CSPBinary.satisfiabilityLanguage,hq]

theorem inP_of_layer (Γ : Language D) (w : (Fin m→D)→D) (hΓ : Preserves Γ w)
    (layer : Layer D) (hstep : LayerCorrect w (CSP.maxLanguageArity Γ) layer) :
    InP (CSPBinary.satisfiabilityLanguage Γ) :=
  ⟨decide Γ layer,⟨compiled Γ layer⟩,decide_correct Γ w hΓ layer hstep⟩

end ImpDichotomy.Complexity.FiniteCSPBinaryCompiler
