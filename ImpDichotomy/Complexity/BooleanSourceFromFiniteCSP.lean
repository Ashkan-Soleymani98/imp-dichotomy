import ImpDichotomy.Complexity.FiniteBooleanManyOneReduction
import ImpDichotomy.Complexity.CoreConstantsManyOneReduction
import ImpDichotomy.Reduction.BooleanNAE
import ImpDichotomy.Complexity.CSPSatisfiabilityComplexity

/-!
# The precise remaining Cook--Levin source obligation

It suffices to compile each actual NP verifier to a fixed finite CSP
language depending on that verifier. The proved finite-to-Boolean and
non-Taylor-core reductions then make the single Boolean NAE template
NP-complete. The compiler hypothesis below is explicit and remains to be
proved; it is not declared as an axiom or a complexity-class definition.
-/

namespace ImpDichotomy.Complexity.BooleanSource

open Reduction

theorem nae_npComplete_of_finiteCSP_compiler
    (hcompiler : ∀ L : DecisionLanguage, InNP L →
      ∃ (E : Type) (_ : Fintype E) (Γ : Language E),
        Nonempty (ManyOneReduction L (CSPBinary.satisfiabilityLanguage Γ))) :
    NPComplete (CSPBinary.satisfiabilityLanguage BooleanNAE.language) := by
  classical
  refine ⟨CSPBinary.satisfiabilityLanguage_inNP BooleanNAE.language (Equiv.refl (Fin 2)), ?_⟩
  intro L hL
  obtain ⟨E,finiteE,Γ,⟨r⟩⟩ := hcompiler L hL
  letI := finiteE
  let e := Fintype.equivFin E
  let rb := FiniteBooleanBinary.reduction Γ e
  obtain ⟨rc⟩ := CoreConstantsBinary.exists_boolean_reduction_of_nonempty BooleanNAE.language BooleanNAE.isCore
    (Equiv.refl (Fin 2)) BooleanNAE.not_hasTaylor (FiniteBooleanCoding.language Γ e)
  exact ⟨r.trans (rb.trans rc)⟩

end ImpDichotomy.Complexity.BooleanSource
