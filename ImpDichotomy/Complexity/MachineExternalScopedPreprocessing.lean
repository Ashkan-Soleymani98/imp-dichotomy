import ImpDichotomy.Complexity.ScopedPreprocessingProgram
import ImpDichotomy.Complexity.InitialScopedInstanceCorrectness

/-! # The actual external binary-input scoped preprocessing entry point

The original exact decoder and all declaration, name, arity, index and degree
checks precede the fixed-table writer. Malformed words yield explicit
rejection. Valid input bytes retain the complete original instance, including
repeated scopes, nullaries and unused declarations, through the actual loop.
-/

namespace ImpDichotomy.Complexity.ExternalScopedPreprocessingMachine

open Turing Computability MachineComposition Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {k m : ℕ}

noncomputable def preprocess (Γ : Language D) (d : ℕ) (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (bits : Bits) : ScopedReductionIterationMachine.State (D := D) :=
  let parsed := InitialScopedInstanceMachine.parse Γ d bits
  if parsed.1 then ScopedReductionIterationMachine.run (R := CSP.maxLanguageArity Γ) domain w solve parsed.2
  else (true,(false,InitialScopedInstanceMachine.empty))

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime bitsEncoding (ScopedReductionIterationMachine.stateEncoding (D := D)) (preprocess Γ d domain w solve) := by
  have hp := InitialScopedInstanceMachine.computableInPolyTime Γ d
  have hv := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hr := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hy := MachineComposition.comp hr (ScopedReductionIterationMachine.computableInPolyTime (R := CSP.maxLanguageArity Γ) domain w solve hsolve)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding (ScopedReductionIterationMachine.stateEncoding (D := D)) false hv hy
    (constantEncodedComputableInPolyTime bitsEncoding (ScopedReductionIterationMachine.stateEncoding (D := D))
      (true,(false,InitialScopedInstanceMachine.empty)))

theorem preprocess_encode {Γ : Language D} {d : ℕ} (q : Input Γ d) (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) :
    preprocess Γ d domain w solve ((BinaryInput.inputCodec Γ d).encode q)=
      ScopedReductionIterationMachine.run (R := CSP.maxLanguageArity Γ) domain w solve
        (InitialScopedInstanceMachine.initial Γ (BinaryInput.Unbounded.eraseInput q)) := by
  simp only [preprocess,InitialScopedInstanceMachine.parse_encode,if_true]

theorem preprocess_malformed (Γ : Language D) (d : ℕ) (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) :
    preprocess Γ d domain w solve bits=(true,(false,InitialScopedInstanceMachine.empty)) := by
  simp only [preprocess,InitialScopedInstanceMachine.parse_invalid Γ d bits h,Bool.false_eq_true,if_false]

theorem preprocess_encode_spec {Γ : Language D} {d : ℕ} (q : Input Γ d)
    (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w) (ht : Preserves Γ w)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin q.declarations.length) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<(CSP.scopedInstanceOf q.instance CSP.fullDomains).maxDomainSize →
      Q.BoundedArity (CSP.maxLanguageArity Γ) → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    ScopedReductionStepMachine.StateSpec (CSP.scopedInstanceOf q.instance CSP.fullDomains) w
      (preprocess Γ d domain w solve ((BinaryInput.inputCodec Γ d).encode q)) ∧
    ScopedReductionIterationMachine.Halted (preprocess Γ d domain w solve ((BinaryInput.inputCodec Γ d).encode q)) := by
  rw [preprocess_encode]
  apply ScopedReductionIterationMachine.run_spec domain w hw _ (CSP.scopedInstanceOf_boundedArity _ _)
    _ (InitialScopedInstanceMachine.initial_represents q) (fun _ _ _ => Finset.mem_univ _) _ solve hIH
  intro c hc
  obtain ⟨source,_,rfl⟩:=List.mem_map.mp hc
  exact CSP.scopedConstraintOf_closed ht source

theorem rejected_input_unsat {Γ : Language D} {d : ℕ} (q : Input Γ d)
    (domain : D ≃ Fin k) (w : (Fin m → D) → D) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hspec : ScopedReductionStepMachine.StateSpec (CSP.scopedInstanceOf q.instance CSP.fullDomains) w
      (preprocess Γ d domain w solve ((BinaryInput.inputCodec Γ d).encode q)))
    (hreject : (preprocess Γ d domain w solve ((BinaryInput.inputCodec Γ d).encode q)).1=true) :
    q.instance.Solutions=∅ := by
  obtain ⟨_,_,_,_,_,hno,_,_⟩:=hspec
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro φ hφ
  apply hno hreject
  refine ⟨CSP.allVariablesAssignment q.instance CSP.fullDomains φ,?_⟩
  exact (CSP.scopedInstanceOf_solution_iff q.instance CSP.fullDomains φ).mpr ⟨hφ,fun _ => Finset.mem_univ _⟩

end ImpDichotomy.Complexity.ExternalScopedPreprocessingMachine
