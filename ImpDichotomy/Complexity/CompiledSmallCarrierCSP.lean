import ImpDichotomy.Complexity.MachineFiniteCSPBinaryCompiler
import ImpDichotomy.Complexity.IrreducibilityRepresentationCorrectness

/-!
# A concrete fully discharged instance of the finite-depth compiler

For an empty or singleton carrier the actual feasibility machine is a
complete layer. Compiling it supplies the exact all-word CSP decider,
including false nullaries and unused empty domains. No recursive solver
correctness or local-layer premise remains in this specialization.
-/

namespace ImpDichotomy.Complexity.CompiledSmallCarrierCSP

open Turing Computability Algebra ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {R : ℕ}

def identityOperation (a : Fin 1 → D) : D := a 0

noncomputable def layer (D : Type) [Fintype D] [DecidableEq D] : Layer D where
  body := fun _ => ScopedBaseCaseMachine.check
  compile := fun _ _ => ScopedBaseCaseMachine.computableInPolyTime

theorem layer_correct (hcard : Fintype.card D≤1) :
    LayerCorrect (identityOperation (D := D)) R (layer D) := by
  intro child n P raw _ hraw _
  exact ScopedBaseCaseMachine.check_of_represents P raw hraw ((maxDomainSize_le_card P).trans hcard)

theorem preserves_identity (Γ : Language D) : Preserves Γ (identityOperation (D := D)) :=
  fun _ _ hrows => hrows 0

theorem satisfiability_inP (Γ : Language D) (hcard : Fintype.card D≤1) :
    InP (CSPBinary.satisfiabilityLanguage Γ) :=
  FiniteCSPBinaryCompiler.inP_of_layer Γ identityOperation (preserves_identity Γ) (layer D)
    (layer_correct hcard)

end ImpDichotomy.Complexity.CompiledSmallCarrierCSP
