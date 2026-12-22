import ImpDichotomy.Complexity.NPVerifierWriterCorrectness
import ImpDichotomy.Complexity.BooleanSourceFromFiniteCSP

/-!
# Cook--Levin for the concrete finite-machine complexity classes

Every actual NP verifier is compiled into the original binary syntax of
one fixed finite CSP language. The map carries an actual TM2 polynomial
execution certificate. The existing finite-to-Boolean and non-Taylor-core
machines then give one explicit NP-complete Boolean NAE language.
-/

namespace ImpDichotomy.Complexity.CookLevin

open Turing Computability

theorem finiteCSP_compiler (L : DecisionLanguage) (hL : InNP L) :
    ∃ (E : Type) (_ : Fintype E) (Γ : Language E),
      Nonempty (ManyOneReduction L (CSPBinary.satisfiabilityLanguage Γ)) := by
  obtain ⟨q,verify,⟨ht⟩,hcorrect⟩ := hL
  refine ⟨TableauCSP.Value ht.tm,TableauCSP.valueFintype ht.tm,TableauCSP.language ht.tm,?_⟩
  refine ⟨{
    map := NPVerifierTableau.Writer.map q ht
    time := ⟨NPVerifierTableau.Writer.computableInPolyTime q ht⟩
    correct := ?_
  }⟩
  intro x
  exact (hcorrect x).trans (NPVerifierTableau.Writer.correct q ht x).symm

theorem boolean_nae_npComplete :
    NPComplete (CSPBinary.satisfiabilityLanguage Reduction.BooleanNAE.language) :=
  BooleanSource.nae_npComplete_of_finiteCSP_compiler finiteCSP_compiler

end ImpDichotomy.Complexity.CookLevin
