import ImpDichotomy.Complexity.MaintainedLinearProbeCoverage

/-!
# Fixed-reference coverage of the actual current query

The realized set is built from solutions of the supplied current constraints.
Its sum closure is proved from preservation of those actual tables. The only
decision correctness premise is the strict-smaller fibre hypothesis for the
actual supplied program; no quotient-solution lifting principle is assumed.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

def queryRealizedClasses (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars) :
    Set (LinearSolutionImage.Classes w P) :=
  {a | ∃ψ∈(LinearTemplateFibreMachine.withConstraints P cs hscope).Solutions,∀x,
    LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=(a x).val}

noncomputable def queryRealized (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars) :
    Set (LinearSolutionImage.Space w hm raw) :=
  LinearSolutionImage.coordinates w hm P hclosed hne raw hraw '' queryRealizedClasses w P cs hscope

theorem queryRealized_closed (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (htables : ∀c∈cs,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table) :
    IsSubuniverse (sumOperation (G := LinearSolutionImage.Space w hm raw) (k := m))
      (queryRealized w hm P hclosed hne raw hraw cs hscope) := by
  apply (LinearSolutionImage.coordinatesHom w hm P hclosed hne raw hraw).image_isSubuniverse
  change IsSubuniverse (LinearSolutionImage.classOperation w (LinearTemplateFibreMachine.withConstraints P cs hscope) hclosed hne)
    (LinearSolutionImage.realizedClasses w (LinearTemplateFibreMachine.withConstraints P cs hscope))
  exact LinearSolutionImage.realizedClasses_closed w (LinearTemplateFibreMachine.withConstraints P cs hscope) hclosed hne htables

theorem probe_mem_queryRealized_iff (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (charts : Data) (t : LinearAffineProbeMachine.Probe) :
    probeVector w hm P hclosed hne raw hraw charts t∈queryRealized w hm P hclosed hne raw hraw cs hscope ↔
      ∃ψ∈(LinearTemplateFibreMachine.withConstraints P cs hscope).Solutions,∀x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
          assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,raw))) x := by
  constructor
  · rintro ⟨a,ha,heq⟩
    have h := LinearSolutionImage.coordinates_injective w hm P hclosed hne raw hraw heq
    rw [h] at ha
    exact ha
  · intro h
    exact ⟨LinearSolutionImage.fromValues w hm P hclosed hne (values w hm (t,(charts,raw))),h,rfl⟩

theorem full_iff_affineTarget_realized (hw : IsIdempotent w)
    (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀c∈cs,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (query : ScopedInstanceMachine.Data (D := D))
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),query)=true ↔
      affineTarget w hm raw charts⊆queryRealized w hm P hclosed hne raw hraw cs hscope := by
  rw [full_correct_of_smaller w hm hw P hclosed hne cs hscope hbound htables hmax hproper raw query hraw hquery charts solve hIH]
  rw [affineTarget_subset_iff_probes w hm P hclosed hne raw hraw charts
    (queryRealized w hm P hclosed hne raw hraw cs hscope)
    (queryRealized_closed w hm P hclosed hne raw hraw cs hscope htables)]
  exact forall_congr' fun t=>forall_congr' fun ht=>
    (probe_mem_queryRealized_iff w hm P hclosed hne raw hraw cs hscope charts t).symm

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
