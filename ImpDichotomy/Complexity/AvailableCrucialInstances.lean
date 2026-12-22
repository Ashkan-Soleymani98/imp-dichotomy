import ImpDichotomy.Complexity.CrucialIndexedPools

/-!
# The actual finite-pool representative writer yields a native crucial instance

All local compatibility, source-weakening, no-dummy and arbitrary-constraint
completeness guards are discharged by the emitted weakening catalogue.
Only the actual maximal-deletion/fibre witnesses remain as mathematical
inputs; no cruciality or all-weaker-solution principle is assumed.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CrucialMaskMachine CSP.Heterogeneous CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}

noncomputable def availableRepresentatives (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hcard P.domains).constraints.length → Bool) :
    CSP.ScopedInstance (Fin n) D :=
  CrucialRepresentativeMachine.representativeInstance P
    (poolInstance w P hcard P.domains).constraints.get
    (fun i => (poolInstance w P hcard P.domains).scopes_subset _ (List.get_mem _ i))
    (indexedAvailable (w := w) P hcard raw hraw) flags

theorem availableRepresentatives_represents (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hcard P.domains).constraints.length → Bool)
    (probes : List (CrucialFibreCoverageMachine.Probe (D := D))) (running : Bool) :
    ScopedInstanceMachine.Represents (availableRepresentatives (w := w) P hcard raw hraw flags)
      (CrucialRepresentativeMachine.query ((probes,raw),
        (running,pack flags (indexedAvailable (w := w) P hcard raw hraw)))) :=
  CrucialRepresentativeMachine.query_represents P _ _ raw hraw _
    (indexedAvailable_represents P hcard raw hraw) flags probes running

theorem availableRepresentatives_isCrucial (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hcard P.domains).constraints.length → Bool)
    (hup : CoverageDeletion.Upward Finset.univ (active flags)
      (CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw)))
    {Z : Type} (target : Set Z) (fibre : Z → Set (∀ x : P.vars,(P.domains x.val : Set D)))
    (hfull : ∀ i,CoverageDeletion.Minimal (active flags)
        (CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw)) i →
      CoverageDeletion.Full target fibre
        (fun j => (((poolInstance w P hcard P.domains).domainSystem ⟨P.domains,hclosed⟩).constraint j).predicate)
        (CoverageDeletion.remove (active flags)
          (CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw)) i))
    (z : Z) (hz : z ∈ target) (hfibre : (fibre z).Nonempty)
    (B : ∀ x : P.vars,Set (P.domains x.val : Set D))
    (hB : ∀ a,a ∈ fibre z ↔ ∀ x,a x ∈ B x)
    (homit : ¬∃ a ∈ fibre z,CoverageDeletion.Holds (active flags)
      (fun j => (((poolInstance w P hcard P.domains).domainSystem ⟨P.domains,hclosed⟩).constraint j).predicate) a) :
    ((availableRepresentatives (w := w) P hcard raw hraw flags).domainSystem ⟨P.domains,hclosed⟩).IsCrucial
      (P.domainOperations ⟨P.domains,hclosed⟩) B := by
  let A : ClosedDomains (X := Fin n) w := ⟨P.domains,hclosed⟩
  apply CrucialRepresentativeMachine.literal_representative_isCrucial P hne
    (poolInstance w P hcard P.domains).constraints.get
    (fun i => (poolInstance w P hcard P.domains).scopes_subset _ (List.get_mem _ i))
    (indexedAvailable (w := w) P hcard raw hraw) (indexedAvailable_represents P hcard raw hraw)
    flags hclosed (P.domainSystem A)
  · intro i
    exact poolConstraint_weaker_original P hcard A i
  · intro d hd hweak
    obtain ⟨j,hj⟩ := hweak
    obtain ⟨i,hi,hpred⟩ := poolInstance_native_complete P hcard A (fun x => hne x.val x.property) j d hd hj
    exact ⟨i,Finset.mem_univ _,hi,hpred⟩
  · exact hup
  · exact hfull
  · intro i
    exact poolConstraint_noDummy P hcard A (fun x => hne x.val x.property) i
  · exact hz
  · exact hfibre
  · exact hB
  · exact homit

end ImpDichotomy.Complexity.LocalWeakeningMachine
