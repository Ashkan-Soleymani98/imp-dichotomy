import ImpDichotomy.Complexity.MaintainedCrucialProbe

/-!
# Actual maximal-pool report gives a crucial instance at its exact final probe

Every deletion coverage premise is derived from the actual smaller CSP
program. The final omitted probe is recomputed after maximal deletion;
its literal named assignment is retained in the conclusion. No existential
replacement of that reported fibre, cruciality premise, or semantic trial
coverage hypothesis occurs in the public result.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def crucialState (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : CrucialIterationMachine.State (D := D) :=
  CrucialIterationMachine.run solve (MaximalCrucialQueryMachine.setup (R := R) w
    (namedProbes w hm (charts,raw),raw))

theorem actual_crucial_report (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hbad : CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=false) :
    let state := crucialState w hm R charts solve raw
    let report := MaximalCrucialQueryMachine.report solve state
    ∃ (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
      (t : LinearAffineProbeMachine.Probe),
      state.2.2=pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) ∧
      ScopedInstanceMachine.Represents (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags)
        (CrucialRepresentativeMachine.query state) ∧
      report.2.1=true ∧ t∈probes w hm charts ∧ report.2.2=assignment w hm (t,(charts,raw)) ∧
      ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
        ⟨P.domains,hclosed⟩).IsCrucial (P.domainOperations ⟨P.domains,hclosed⟩)
          (nativeDomains w hm P hclosed hne raw hraw (probeVector w hm P hclosed hne raw hraw charts t)) := by
  let pool := LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw
  let state := crucialState w hm R charts solve raw
  let reference := (namedProbes w hm (charts,raw),raw)
  obtain ⟨flags,hflags,hup,hrep,htrials⟩ :=
    LocalWeakeningMachine.representative_run_spec (w := w) P hbound raw hraw reference.1 solve
  have hinitial := initial_available_notFull w hm hw P hclosed hne hbound htables hmax hproper
    raw hraw charts solve hIH hbad
  have hinitial' : CrucialFibreCoverageMachine.full solve
      ((MaximalCrucialQueryMachine.setup (R := R) w reference).1.1,query
        ((MaximalCrucialQueryMachine.setup (R := R) w reference).1.2,
          (MaximalCrucialQueryMachine.setup (R := R) w reference).2))=false := by
    rw [LocalWeakeningMachine.setup_indexedAvailable P hbound raw hraw reference.1]
    exact hinitial
  obtain ⟨hflag,hmem,hfailed⟩ := MaximalCrucialQueryMachine.report_failed_probe solve
    (MaximalCrucialQueryMachine.setup (R := R) w reference) hinitial'
  obtain ⟨t,ht,htname⟩ := List.mem_map.mp hmem
  have href : state.1=reference := CrucialIterationMachine.run_reference solve _
  change state.2.2=pack flags pool at hflags
  change assignment w hm (t,(charts,raw))=(MaximalCrucialQueryMachine.report solve state).2.2 at htname
  have hquery : MaximalCrucialQueryMachine.query state=query (raw,pack flags pool) := by
    change query (state.1.2,state.2.2)=_
    rw [href,hflags]
  have hfail : solve (LinearFibreMachine.fibre (query (raw,pack flags pool),assignment w hm (t,(charts,raw))))=false := by
    have hf := hfailed
    change solve (LinearFibreMachine.fibre (MaximalCrucialQueryMachine.query state,
      (MaximalCrucialQueryMachine.report solve state).2.2))=false at hf
    rw [hquery,←htname] at hf
    exact hf
  have hfull : ∀ i,CoverageDeletion.Minimal (active flags) (poolLe (List.ofFn P.domains) pool) i →
      CoverageDeletion.Full (affineTarget w hm raw charts) (nativeFibre w hm P hclosed hne raw hraw)
        (fun j => (((LocalWeakeningMachine.poolInstance w P hbound P.domains).domainSystem
          ⟨P.domains,hclosed⟩).constraint j).predicate)
        (CoverageDeletion.remove (active flags) (poolLe (List.ofFn P.domains) pool) i) := by
    intro i hi
    have hf := (full_available_mask_iff_nativeFull w hm hw P hclosed hne raw hraw hbound hmax hproper charts solve hIH
      (removeFlags (List.ofFn P.domains) pool flags i)).mp (htrials i hi)
    simpa only [active_removeFlags] using hf
  have homit := failed_available_probe_omitted w hm hw P hclosed hne raw hraw hbound hmax hproper charts solve hIH flags t hfail
  have hcr := LocalWeakeningMachine.availableRepresentatives_isCrucial P hbound hclosed hne raw hraw flags hup
    (affineTarget w hm raw charts) (nativeFibre w hm P hclosed hne raw hraw) hfull
    (probeVector w hm P hclosed hne raw hraw charts t)
    (probeVector_mem_affineTarget w hm P hclosed hne raw hraw charts t ht)
    (nativeFibre_nonempty w hm P hclosed hne raw hraw _)
    (nativeDomains w hm P hclosed hne raw hraw _)
    (nativeFibre_iff_domains w hm P hclosed hne raw hraw _) homit
  exact ⟨flags,t,hflags,hrep,hflag,ht,htname.symm,hcr⟩

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
