import ImpDichotomy.Complexity.MaintainedParameterTarget
import ImpDichotomy.Complexity.MaintainedCrucialRunCoverage

/-! # Exact actual-chart parameter fibres and all-weaker replacement coverage -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.Heterogeneous CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {m n R l : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (charts : Data)

theorem nativeFibre_parameter_iff (v : Parameters w hm charts)
    (a : ∀ x : P.vars,(P.domains x.val : Set D)) :
    a∈nativeFibre w hm P hclosed hne raw hraw (parameterChart w hm raw charts v) ↔
      ∀ x,localQuotientHom w hm P hclosed hne x (a x)=actualSumParameterMap w hm P hclosed hne raw hraw hw charts v x := by
  change (∀ x,LinearSolutionImage.codeMap w P hclosed x (a x)=
      LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw (parameterChart w hm raw charts v) x) ↔
    ∀ x,(LinearEquationDictionary.variableWitness w hm P hclosed hne x).equiv _=
      (LinearEquationDictionary.variableWitness w hm P hclosed hne x).equiv _
  exact forall_congr' fun x => (LinearEquationDictionary.variableWitness w hm P hclosed hne x).equiv.apply_eq_iff_eq.symm

theorem parameter_fibre_relation_iff (Q : System P.vars (fun x => (P.domains x.val : Set D)) l)
    (v : Parameters w hm charts) :
    v∈fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) ↔
    ∃ a∈nativeFibre w hm P hclosed hne raw hraw (parameterChart w hm raw charts v),a∈Q.Solutions := by
  constructor
  · rintro ⟨a,ha,hreal⟩
    exact ⟨a,(nativeFibre_parameter_iff w hm hw P hclosed hne raw hraw charts v a).mpr hreal,ha⟩
  · rintro ⟨a,haf,ha⟩
    exact ⟨a,ha,(nativeFibre_parameter_iff w hm hw P hclosed hne raw hraw charts v a).mp haf⟩

include hw in
theorem actual_parameter_afterWeakening_coverage (hbound : P.BoundedArity R)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hflags : (crucialState w hm R charts solve raw).2.2=
      CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw))
    (selected : Fin (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).constraints.length)
    (v : Parameters w hm charts) :
    ∃ a∈((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
        ⟨P.domains,hclosed⟩).solutionsAfterWeakening (P.domainOperations ⟨P.domains,hclosed⟩) selected,
      ∀ x,localQuotientHom w hm P hclosed hne x (a x)=actualSumParameterMap w hm P hclosed hne raw hraw hw charts v x := by
  obtain ⟨a,haf,ha⟩ := actual_flags_afterWeakening_coverage w hm hw P hclosed hne hbound hmax hproper
    raw hraw charts solve hIH flags hflags selected (parameterChart w hm raw charts v)
      (parameterChart_mem_target w hm raw charts v)
  exact ⟨a,ha,(nativeFibre_parameter_iff w hm hw P hclosed hne raw hraw charts v a).mp haf⟩

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
