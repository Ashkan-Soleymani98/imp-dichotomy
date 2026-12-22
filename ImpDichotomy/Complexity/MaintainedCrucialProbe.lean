import ImpDichotomy.Complexity.MaintainedCrucialInitialCoverage

/-! # A failed actual named probe omits its exact native chart fibre -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n N R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

include hw in
theorem failed_mask_probe_omitted
    (typed : Fin N → ScopedConstraint (Fin n) D) (hscope : ∀ i,(typed i).scope⊆P.vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (hR : ∀ i,(typed i).scope.card≤R)
    (htables : ∀ i,IsSubuniverse (powerOperation w) ((typed i).table : Set ((typed i).scope → D)))
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) (flags : Fin N → Bool)
    (t : LinearAffineProbeMachine.Probe)
    (hbad : solve (LinearFibreMachine.fibre (query (raw,pack flags pool),assignment w hm (t,(charts,raw))))=false) :
    ¬∃ a∈nativeFibre w hm P hclosed hne raw hraw (probeVector w hm P hclosed hne raw hraw charts t),
      CoverageDeletion.Holds (active flags) (fun i => (nativePool P.vars P.domains typed hscope i).predicate) a := by
  rintro ⟨a,haf,ha⟩
  let Q := selectedInstance P typed hscope flags
  have hnative := (selectedInstance_native_solutions P typed hscope flags hclosed a).mpr ha
  have hr := (queryRealized_iff_native w hm P hclosed hne raw hraw Q.constraints Q.scopes_subset _).mpr ⟨a,haf,hnative⟩
  have hsol := (probe_mem_queryRealized_iff w hm P hclosed hne raw hraw Q.constraints Q.scopes_subset charts t).mp hr
  have htest := (test_correct_of_smaller w hm hw P hclosed hne Q.constraints Q.scopes_subset
    (selectedInstance_boundedArity P typed hscope flags hR)
    (selectedInstance_tables_closed P typed hscope flags htables) hmax hproper raw _ hraw
    (selectedInstance_represents P typed hscope raw hraw pool hreps flags) charts t solve hIH).mpr hsol
  change solve (LinearFibreMachine.fibre (query (raw,pack flags pool),assignment w hm (t,(charts,raw))))=true at htest
  rw [hbad] at htest
  cases htest

include hw in
theorem failed_available_probe_omitted (hbound : P.BoundedArity R)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (t : LinearAffineProbeMachine.Probe)
    (hbad : solve (LinearFibreMachine.fibre (query (raw,pack flags
      (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)),assignment w hm (t,(charts,raw))))=false) :
    ¬∃ a∈nativeFibre w hm P hclosed hne raw hraw (probeVector w hm P hclosed hne raw hraw charts t),
      CoverageDeletion.Holds (active flags)
        (fun i => (((LocalWeakeningMachine.poolInstance w P hbound P.domains).domainSystem
          ⟨P.domains,hclosed⟩).constraint i).predicate) a := by
  exact failed_mask_probe_omitted w hm hw P hclosed hne raw hraw
    (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.get
    (fun i => (LocalWeakeningMachine.poolInstance w P hbound P.domains).scopes_subset _ (List.get_mem _ i))
    _ (LocalWeakeningMachine.indexedAvailable_represents P hbound raw hraw)
    (fun i => LocalWeakeningMachine.poolInstance_boundedArity P hbound P.domains _ (List.get_mem _ i))
    (fun i => LocalWeakeningMachine.poolInstance_tables_closed P hbound P.domains _ (List.get_mem _ i))
    hmax hproper charts solve hIH flags t hbad

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
