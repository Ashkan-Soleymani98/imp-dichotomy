import ImpDichotomy.Complexity.MachineInputValidation
import ImpDichotomy.Complexity.CSPInputLanguage

/-! # Actual binary tractability when every well-formed CSP input is satisfiable -/

namespace ImpDichotomy.Complexity.CSPBinary

theorem satisfiability_inP_of_all_inputs_satisfiable {D : Type} (Γ : Language D)
    (hsat : ∀ q : Input Γ 0,q.instance.Solutions.Nonempty) :
    InP (satisfiabilityLanguage Γ) := by
  refine ⟨InputValidationMachine.bitsCheck Γ 0,
    ⟨InputValidationMachine.bitsComputableInPolyTime Γ 0⟩,?_⟩
  intro bits
  rw [InputValidationMachine.bitsCheck_eq]
  change ((BinaryInput.inputCodec Γ 0).decode bits).isSome=true ↔
    ∃ q : Input Γ 0,(BinaryInput.inputCodec Γ 0).decode bits=some q ∧ q.instance.Solutions.Nonempty
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q,hq,hsat q⟩
  · rintro ⟨q,hq,_⟩
    simp only [hq,Option.isSome_some]

end ImpDichotomy.Complexity.CSPBinary
