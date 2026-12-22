import ImpDichotomy.Complexity.MaintainedLinearAssignmentCorrectness
import ImpDichotomy.Complexity.MachineLinearTemplateFibres

/-! # Literal smaller current-query fibres with a fixed maintained chart -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem fibre_represents (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (CSP.ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (charts : Data) (t : LinearAffineProbeMachine.Probe) :
    ScopedInstanceMachine.Represents
      (LinearFibre.fibreInstance (LinearTemplateFibreMachine.withConstraints P cs hscope)
        (assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,reference)))))
      (LinearFibreMachine.fibre (query,assignment w hm (t,(charts,reference)))) := by
  rw [assignment_exact w hm P hclosed hne reference href]
  exact LinearFibreMachine.fibre_represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query hquery _

theorem test_correct_of_smaller (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (CSP.ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀c∈cs,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (charts : Data) (t : LinearAffineProbeMachine.Probe)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    CrucialFibreCoverageMachine.test solve (assignment w hm (t,(charts,reference)),query)=true ↔
      ∃ψ∈(LinearTemplateFibreMachine.withConstraints P cs hscope).Solutions,∀x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
          assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,reference))) x := by
  let φ := assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,reference)))
  have hvalid : LinearFibre.ValidAssignment w (LinearTemplateFibreMachine.withConstraints P cs hscope) φ :=
    assignmentFromValues_mem w hm P hclosed hne _
  have h := LinearFibreCallMachine.test_correct_of_smaller w hw (LinearTemplateFibreMachine.withConstraints P cs hscope)
    hclosed hbound htables hmax hproper query hquery φ hvalid solve hIH
  simpa only [CrucialFibreCoverageMachine.test,assignment_exact w hm P hclosed hne reference href,
    LinearFibreCallMachine.test,φ] using h

theorem full_correct_of_smaller (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (CSP.ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀c∈cs,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,reference),query)=true ↔
      ∀t∈probes w hm charts,∃ψ∈(LinearTemplateFibreMachine.withConstraints P cs hscope).Solutions,∀x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
          assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,reference))) x := by
  simp only [CrucialFibreCoverageMachine.full,namedProbes,List.all_map,List.all_eq_true,Function.comp_def]
  exact forall_congr' fun t=>forall_congr' fun ht=>
    test_correct_of_smaller w hm hw P hclosed hne cs hscope hbound htables hmax hproper reference query href hquery charts t solve hIH

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
