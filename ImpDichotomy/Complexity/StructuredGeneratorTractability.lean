import ImpDichotomy.Complexity.MachineProjectionGeneratorBases
import ImpDichotomy.Complexity.TaylorCSPTractability
import ImpDichotomy.Algebra.CommutativeTaylor

/-! # Unconditional binary sampling and basis outputs for the supplementary cases

The original singleton-CSP source is instantiated by the checked Taylor-CSP
compiler. The sampling and closure algorithms remain the actual programs
proved above, including empty-carrier and malformed-word handling.
-/

namespace ImpDichotomy.Complexity.StructuredGeneratorTractability

open Algebra Algorithm Reconstruction

variable {D : Type} [Fintype D] [DecidableEq D] {k a : ℕ}

theorem projection_sample (Γ : Language D) (domain : D≃Fin k) (hΓ : HasTaylor Γ) (r d : ℕ) :
    ∃program : Bits→List (List D),
      Nonempty (Turing.TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃G : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
        (∀φ∈G,φ∈q.instance.Solutions) ∧
        Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
        G.length≤projectionSampleCount q.declarations.length k r :=
  ProjectionSampleTotalMachine.exists_program_of_singletonCSP_inP Γ domain r d
    (TaylorCSPTractability.inP _ ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr hΓ))

theorem nearUnanimity_basis (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (u : (Fin a→D)→D) (hu : IsNearUnanimity u) (ha : 0 < a) (hΓ : Preserves Γ u) (label : D→ℚ) :
    ∃program : Bits→List (List D),
      Nonempty (Turing.TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃B : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
        FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  have hTaylor : HasTaylor Γ := ⟨a,ha,u,hΓ,hu.isTaylor ha⟩
  exact ProjectionGeneratorBasisMachine.exists_nearUnanimity_basis_program Γ domain d u hu ha hΓ label
    (TaylorCSPTractability.inP _ ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr hTaylor))

theorem semilattice_basis [SemilatticeInf D] (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (hΓ : Preserves Γ (fun v : Fin 2→D=>v 0⊓v 1)) (label : D→ℚ) :
    ∃program : Bits→List (List D),
      Nonempty (Turing.TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃B : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
        FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  have ht : IsTaylor (fun v : Fin 2→D=>v 0⊓v 1) :=
    isTaylor_of_binary_commutative _ (fun x=>inf_idem x) (fun x y=>inf_comm x y)
  have hTaylor : HasTaylor Γ := ⟨2,by decide,_,hΓ,ht⟩
  exact ProjectionGeneratorBasisMachine.exists_semilattice_basis_program Γ domain d hΓ label
    (TaylorCSPTractability.inP _ ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr hTaylor))

end ImpDichotomy.Complexity.StructuredGeneratorTractability
