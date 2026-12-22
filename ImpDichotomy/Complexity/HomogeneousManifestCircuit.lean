import ImpDichotomy.Complexity.MachineHomogeneousManifestValidation
import ImpDichotomy.Complexity.HomogeneousRawCircuitTyping

/-! # Accepted binary references represent an actual acyclic shared circuit

This is a structural typing result only. The separate monomial table and
original finite-instance witnesses supply its input meanings. No satisfiable
quotient, solution lifting, or arithmetic runtime premise is assumed here.
-/

namespace ImpDichotomy.Complexity.HomogeneousExpansionMachine

open Reduction.Homogeneous HomogeneousCircuitMachine

variable {D : Type} {Γ : Language D} {d : ℕ} {q : Data}

theorem backwards_of_valid (h : HomogeneousManifestValidationMachine.Valid Γ d q) :
    Backwards (q.2.1.length+1) q.2.2.1 := by
  intro i
  have hg:=h.2.2.1 i
  constructor
  · have hb:=hg.2.1; omega
  · intro ht
    have hb:=hg.2.2 ht
    omega

theorem output_bound_of_valid (h : HomogeneousManifestValidationMachine.Valid Γ d q) :
    q.2.2.2<(q.2.1.length+1)+q.2.2.1.length := by
  have hb:=h.2.2.2
  omega

theorem exists_typedCircuit_of_valid (h : HomogeneousManifestValidationMachine.Valid Γ d q) :
    ∃ C : Circuit (Fin (q.2.1.length+1)) q.2.2.1.length,
      ∀ (w : ℕ) (input : Fin (q.2.1.length+1) → Fin w → ℚ),
        output ((q.2.2.1.map prepareGate,canonicalRows input),q.2.2.2)=
          RationalRowMachine.canonicalRow
            (C.output (boundedReference q.2.2.2 (output_bound_of_valid h)) input) := by
  obtain ⟨C,hC⟩:=exists_typed_output (q.2.1.length+1) q.2.2.1 (backwards_of_valid h)
  exact ⟨C,fun w input => hC w input q.2.2.2 (output_bound_of_valid h)⟩

theorem exists_typedCircuit_of_check (h : HomogeneousManifestValidationMachine.check Γ d q=true) :
    ∃ C : Circuit (Fin (q.2.1.length+1)) q.2.2.1.length,
      ∀ (w : ℕ) (input : Fin (q.2.1.length+1) → Fin w → ℚ),
        ∃ ref,output ((q.2.2.1.map prepareGate,canonicalRows input),q.2.2.2)=
          RationalRowMachine.canonicalRow (C.output ref input) := by
  obtain ⟨C,hC⟩:=exists_typedCircuit_of_valid ((HomogeneousManifestValidationMachine.check_eq_true_iff Γ d q).mp h)
  exact ⟨C,fun w input => ⟨_,hC w input⟩⟩

end ImpDichotomy.Complexity.HomogeneousExpansionMachine
