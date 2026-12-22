import ImpDichotomy.Complexity.MaintainedParameterFibres

/-! # The exact reported omitted probe excludes a full parameter relation -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.Heterogeneous CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {m n l : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (charts : Data)

theorem parameter_relation_not_full_of_crucial_probe
    (Q : System P.vars (fun x => (P.domains x.val : Set D)) l)
    [∀ j,DecidableEq (Q.constraint j).Index]
    (t : LinearAffineProbeMachine.Probe) (ht : t∈probes w hm charts)
    (hcr : Q.IsCrucial (P.domainOperations ⟨P.domains,hclosed⟩)
      (nativeDomains w hm P hclosed hne raw hraw (probeVector w hm P hclosed hne raw hraw charts t))) :
    fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts)≠Set.univ := by
  intro hfull
  obtain ⟨v,hv⟩ := exists_parameterChart_of_mem_target w hm raw charts _
    (probeVector_mem_affineTarget w hm P hclosed hne raw hraw charts t ht)
  have hmem : v∈fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) := by rw [hfull]; trivial
  obtain ⟨a,haf,ha⟩ := (parameter_fibre_relation_iff w hm hw P hclosed hne raw hraw charts Q v).mp hmem
  rw [hv] at haf
  obtain ⟨selected⟩ := hcr.nonempty
  have hrestricted : a∈Q.restrictedSolutions
      (nativeDomains w hm P hclosed hne raw hraw (probeVector w hm P hclosed hne raw hraw charts t)) :=
    ⟨ha,(nativeFibre_iff_domains w hm P hclosed hne raw hraw _ a).mp haf⟩
  rw [(hcr.constraint selected).unsatisfiable] at hrestricted
  exact hrestricted

theorem source_parameter_realization
    (Q : System P.vars (fun x => (P.domains x.val : Set D)) l)
    (hQ : (P.domainSystem ⟨P.domains,hclosed⟩).Solutions⊆Q.Solutions)
    (hretains : LinearSolutionImage.realized w hm P hclosed hne raw hraw⊆affineTarget w hm raw charts)
    (ψ : P.vars → D) (hψ : ψ∈P.Solutions) :
    ∃ v,v∈fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) := by
  let a : ∀ x : P.vars,(P.domains x.val : Set D) := fun x => ⟨ψ x,hψ.1 x⟩
  let c : LinearSolutionImage.Classes w P := fun x => LinearSolutionImage.codeMap w P hclosed x (a x)
  have hz : LinearSolutionImage.coordinates w hm P hclosed hne raw hraw c∈affineTarget w hm raw charts :=
    hretains ⟨c,⟨ψ,hψ,fun _ => rfl⟩,rfl⟩
  obtain ⟨v,hv⟩ := exists_parameterChart_of_mem_target w hm raw charts _ hz
  refine ⟨v,(parameter_fibre_relation_iff w hm hw P hclosed hne raw hraw charts Q v).mpr ⟨a,?_,?_⟩⟩
  · apply (nativeFibre_iff_coordinates w hm P hclosed hne raw hraw _ a).mpr
    exact hv.symm
  · exact hQ ((P.domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a).mpr hψ)

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
