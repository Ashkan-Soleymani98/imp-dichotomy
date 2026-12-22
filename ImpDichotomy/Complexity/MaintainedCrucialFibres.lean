import ImpDichotomy.Complexity.LinearSolutionCoordinates
import ImpDichotomy.Complexity.MaintainedLinearQueryCoverage
import ImpDichotomy.CSP.NativeCrucialChartFibres
import ImpDichotomy.CSP.ScopedDomainSystems

/-! # Literal native fibres of the maintained mixed-prime coordinate chart -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary
open CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

noncomputable def nativeFibre (z : LinearSolutionImage.Space w hm raw) :
    Set (∀ x : P.vars,(P.domains x.val : Set D)) :=
  NativeWeakeningPools.chartFibre (LinearSolutionImage.codeMap w P hclosed)
    (LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw) z

noncomputable def nativeDomains (z : LinearSolutionImage.Space w hm raw) (x : P.vars) :
    Set (P.domains x.val : Set D) :=
  NativeWeakeningPools.chartDomains (LinearSolutionImage.codeMap w P hclosed)
    (LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw) z x

theorem nativeFibre_iff_domains (z : LinearSolutionImage.Space w hm raw)
    (a : ∀ x : P.vars,(P.domains x.val : Set D)) :
    a ∈ nativeFibre w hm P hclosed hne raw hraw z ↔
      ∀ x,a x ∈ nativeDomains w hm P hclosed hne raw hraw z x := Iff.rfl

theorem nativeFibre_nonempty (z : LinearSolutionImage.Space w hm raw) :
    (nativeFibre w hm P hclosed hne raw hraw z).Nonempty :=
  NativeWeakeningPools.chartFibre_nonempty (LinearSolutionImage.codeMap w P hclosed)
    (LinearSolutionImage.codeMap_surjective w P hclosed)
    (LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw) z

theorem nativeFibre_iff_coordinates (z : LinearSolutionImage.Space w hm raw)
    (a : ∀ x : P.vars,(P.domains x.val : Set D)) :
    a ∈ nativeFibre w hm P hclosed hne raw hraw z ↔
      LinearSolutionImage.coordinates w hm P hclosed hne raw hraw
        (fun x => LinearSolutionImage.codeMap w P hclosed x (a x))=z := by
  constructor
  · intro h
    have heq := funext h
    rw [heq,LinearSolutionImage.coordinates_classesFromCoordinates]
  · intro h
    have heq := LinearSolutionImage.coordinates_injective w hm P hclosed hne raw hraw
      (h.trans (LinearSolutionImage.coordinates_classesFromCoordinates w hm P hclosed hne raw hraw z).symm)
    exact fun x => congrFun heq x

theorem queryRealized_iff_native (cs : List (ScopedConstraint (Fin n) D))
    (hscope : ∀ c∈cs,c.scope⊆P.vars) (z : LinearSolutionImage.Space w hm raw) :
    z ∈ queryRealized w hm P hclosed hne raw hraw cs hscope ↔
      ∃ a ∈ nativeFibre w hm P hclosed hne raw hraw z,
        a ∈ ((LinearTemplateFibreMachine.withConstraints P cs hscope).domainSystem ⟨P.domains,hclosed⟩).Solutions := by
  constructor
  · rintro ⟨c,⟨ψ,hψ,hcodes⟩,hcoord⟩
    let a : ∀ x : P.vars,(P.domains x.val : Set D) := fun x => ⟨ψ x,hψ.1 x⟩
    refine ⟨a,(nativeFibre_iff_coordinates w hm P hclosed hne raw hraw z a).mpr ?_,?_⟩
    · have hc : (fun x => LinearSolutionImage.codeMap w P hclosed x (a x))=c :=
        funext (fun x => Subtype.ext (hcodes x))
      rwa [hc]
    · exact ((LinearTemplateFibreMachine.withConstraints P cs hscope).domainSystem_solutions_iff
        ⟨P.domains,hclosed⟩ a).mpr hψ
  · rintro ⟨a,haf,ha⟩
    refine ⟨(fun x => LinearSolutionImage.codeMap w P hclosed x (a x)),?_,
      (nativeFibre_iff_coordinates w hm P hclosed hne raw hraw z a).mp haf⟩
    refine ⟨fun x => (a x).val,?_,fun _ => rfl⟩
    exact ((LinearTemplateFibreMachine.withConstraints P cs hscope).domainSystem_solutions_iff
      ⟨P.domains,hclosed⟩ a).mp ha

theorem full_iff_nativeTarget (hw : IsIdempotent w)
    (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀ c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀ c∈cs,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (query : ScopedInstanceMachine.Data (D := D))
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),query)=true ↔
      ∀ z∈affineTarget w hm raw charts,∃ a∈nativeFibre w hm P hclosed hne raw hraw z,
        a∈((LinearTemplateFibreMachine.withConstraints P cs hscope).domainSystem ⟨P.domains,hclosed⟩).Solutions := by
  rw [full_iff_affineTarget_realized w hm P hclosed hne raw hraw hw cs hscope hbound htables
    hmax hproper query hquery charts solve hIH]
  exact forall_congr' fun z => forall_congr' fun _ => queryRealized_iff_native w hm P hclosed hne raw hraw cs hscope z

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
