import ImpDichotomy.Complexity.LinearParameterFibreCorrectness

/-! # Actual fibre queries with a fixed reference parameterization

Reference Gaussian data and queried constraint tables are separate inputs.
Changing the queried constraints therefore does not recompute or change the
reference quotient parameterization. The semantic endpoint covers literal
constraint replacement with unchanged declarations and current domains.
-/

namespace ImpDichotomy.Complexity.LinearTemplateFibreMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev References := ScopedInstanceMachine.Data (D := D) × ScopedInstanceMachine.Data (D := D)
def referencesEncoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
def inputEncoding := ProductMachine.encoding (LinearParameterFibreMachine.vectorEncoding p) (referencesEncoding (D := D))

noncomputable def classes (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (ZMod p) × References (D := D)) : LinearFibreMachine.Named (D := D) :=
  LinearProbeAssignmentMachine.assignment w hm R
    (LinearParameterFibreMachine.probe p w hm R (input.1,input.2.1),input.2.1)

noncomputable def classesComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (LinearFibreMachine.namedEncoding (D := D)) (classes p w hm R) := by
  have hv:=productFirstTotalComputableInPolyTime (LinearParameterFibreMachine.vectorEncoding p) (referencesEncoding (D := D))
  have hc:=productSecondTotalComputableInPolyTime (LinearParameterFibreMachine.vectorEncoding p) (referencesEncoding (D := D))
  have hr:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  have hp:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hr)
    (LinearParameterFibreMachine.probeComputableInPolyTime p w hm R)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hr)
    (LinearProbeAssignmentMachine.assignmentComputableInPolyTime w hm R)

noncomputable def fibre (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (ZMod p) × References (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  LinearFibreMachine.fibre (input.2.2,classes p w hm R input)

noncomputable def fibreComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (ScopedInstanceMachine.encoding (D := D)) (fibre p w hm R) := by
  have hc:=productSecondTotalComputableInPolyTime (LinearParameterFibreMachine.vectorEncoding p) (referencesEncoding (D := D))
  have hq:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hq (classesComputableInPolyTime p w hm R))
    LinearFibreMachine.computableInPolyTime

noncomputable def test (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : List (ZMod p) × References (D := D)) : Bool :=
  solve (fibre p w hm R input)

noncomputable def testComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) finEncodingBoolBool (test p w hm R solve) :=
  MachineComposition.comp (fibreComputableInPolyTime p w hm R) hsolve

def withConstraints (P : CSP.ScopedInstance (Fin n) D) (cs : List (CSP.ScopedConstraint (Fin n) D))
    (hscope : ∀ c∈cs,c.scope⊆P.vars) : CSP.ScopedInstance (Fin n) D :=
  ⟨P.vars,P.domains,cs,hscope⟩

theorem fibre_represents (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (CSP.ScopedConstraint (Fin n) D)) (hscope : ∀ c∈cs,c.scope⊆P.vars)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (withConstraints P cs hscope) query) (parameters : List (ZMod p)) :
    ScopedInstanceMachine.Represents
      (LinearFibre.fibreInstance (withConstraints P cs hscope)
        (assignmentFromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R
          (LinearParameterFibreMachine.probe p w hm R (parameters,reference),reference))))
      (fibre p w hm R (parameters,(reference,query))) := by
  rw [fibre,classes,LinearProbeAssignmentMachine.assignment_exact w hm R P hclosed hne reference href]
  exact LinearFibreMachine.fibre_represents (withConstraints P cs hscope) query hquery _

theorem test_correct_of_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (CSP.ScopedConstraint (Fin n) D)) (hscope : ∀ c∈cs,c.scope⊆P.vars)
    (hbound : (withConstraints P cs hscope).BoundedArity R)
    (htables : ∀ c∈cs,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (withConstraints P cs hscope) query)
    (parameters : List (ZMod p)) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    test p w hm R solve (parameters,(reference,query))=true ↔
      ∃ ψ∈(withConstraints P cs hscope).Solutions,∀ x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=assignmentFromValues w hm P hclosed hne
          (LinearProbeAssignmentMachine.values w hm R
            (LinearParameterFibreMachine.probe p w hm R (parameters,reference),reference)) x := by
  let φ:=assignmentFromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R
    (LinearParameterFibreMachine.probe p w hm R (parameters,reference),reference))
  have hvalid : LinearFibre.ValidAssignment w (withConstraints P cs hscope) φ:=assignmentFromValues_mem w hm P hclosed hne _
  have h:=LinearFibreCallMachine.test_correct_of_smaller w hw (withConstraints P cs hscope) hclosed hbound htables
    hmax hproper query hquery φ hvalid solve hIH
  simpa only [test,fibre,classes,LinearProbeAssignmentMachine.assignment_exact w hm R P hclosed hne reference href,
    LinearFibreCallMachine.test] using h

end ImpDichotomy.Complexity.LinearTemplateFibreMachine
