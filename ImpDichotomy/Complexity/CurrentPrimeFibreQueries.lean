import ImpDichotomy.Complexity.CurrentPrimeLearningStepCorrectness

/-! # Exact smaller CSP calls after a maintained affine coordinate change

The queried constraints may differ from the reference constraints. The
current point/basis map is evaluated first, then the fixed reference quotient
map supplies the named classes, and the query tables are restricted to them.
Every call is therefore the literal strictly smaller class fibre stated here.
-/

namespace ImpDichotomy.Complexity.CurrentPrimeLearningStepMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n h q R : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem current_query_correct_of_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (CSP.ScopedConstraint (Fin n) D)) (hscope : ∀ c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀ c∈cs,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (point : Fin h → ZMod p) (basis : Fin q → Fin h → ZMod p) (labels : Fin q → ℕ) (z : Fin q → ZMod p)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    CurrentAffineLearningMachine.oracle (LinearTemplateFibreMachine.test p w hm R solve)
      (List.ofFn z,CurrentAffineLearningMachine.canonicalContext point basis labels (reference,query))=true ↔
      ∃ ψ∈(LinearTemplateFibreMachine.withConstraints P cs hscope).Solutions,∀ x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=assignmentFromValues w hm P hclosed hne
          (LinearProbeAssignmentMachine.values w hm R
            (LinearParameterFibreMachine.probe p w hm R
              (List.ofFn (AffineEquationTransport.parameterize point basis z),reference),reference)) x := by
  rw [CurrentAffineLearningMachine.oracle,CurrentAffineLearningMachine.query_ofFn]
  exact LinearTemplateFibreMachine.test_correct_of_smaller p w hm hw P hclosed hne cs hscope hbound htables hmax hproper
    reference query href hquery _ solve hIH

end ImpDichotomy.Complexity.CurrentPrimeLearningStepMachine
