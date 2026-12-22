import ImpDichotomy.Complexity.AvailableRepresentativeGuards

/-! # Every target fibre is realized after weakening each literal representative -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CrucialMaskMachine CSP.Heterogeneous CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}

theorem availableRepresentatives_afterWeakening_coverage
    (P : CSP.ScopedInstance (Fin n) D) (hbound : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (poolInstance w P hbound P.domains).constraints.length → Bool)
    (hup : CoverageDeletion.Upward Finset.univ (active flags)
      (CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hbound raw hraw)))
    {Z : Type} (target : Set Z) (fibre : Z → Set (∀ x : P.vars,(P.domains x.val : Set D)))
    (hfull : ∀ i,CoverageDeletion.Minimal (active flags)
        (CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hbound raw hraw)) i →
      CoverageDeletion.Full target fibre
        (fun j => (((poolInstance w P hbound P.domains).domainSystem ⟨P.domains,hclosed⟩).constraint j).predicate)
        (CoverageDeletion.remove (active flags)
          (CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hbound raw hraw)) i))
    (selected : Fin (availableRepresentatives (w := w) P hbound raw hraw flags).constraints.length)
    (z : Z) (hz : z ∈ target) :
    ∃ a∈fibre z,a∈((availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
      ⟨P.domains,hclosed⟩).solutionsAfterWeakening (P.domainOperations ⟨P.domains,hclosed⟩) selected := by
  let A : ClosedDomains (X := Fin n) w := ⟨P.domains,hclosed⟩
  let native := ((poolInstance w P hbound P.domains).domainSystem A).constraint
  let e := CrucialRepresentativeMachine.nativeRepresentativeEquiv P hne
    (poolInstance w P hbound P.domains).constraints.get
    (fun i => (poolInstance w P hbound P.domains).scopes_subset _ (List.get_mem _ i))
    (indexedAvailable (w := w) P hbound raw hraw) (indexedAvailable_represents P hbound raw hraw) flags
  have horder : CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hbound raw hraw)=
      NativeWeakeningPools.poolLe native := indexedAvailable_poolLe P hbound hclosed hne raw hraw
  have hcomplete : NativeWeakeningPools.Complete native (P.domainSystem A) (P.domainOperations A) Finset.univ := by
    intro d hd ⟨j,hj⟩
    obtain ⟨i,hi,hpred⟩ := poolInstance_native_complete P hbound A (fun x => hne x.val x.property) j d hd hj
    exact ⟨i,Finset.mem_univ _,hi,hpred⟩
  have hcov := NativeWeakeningPools.representativeSystem_allWeaker_coverage native Finset.univ (active flags)
    (P.domainSystem A) (P.domainOperations A) (fun i _ => poolConstraint_weaker_original P hbound A i)
    hcomplete (by rwa [←horder]) target fibre (by simpa only [←horder] using hfull) e selected z hz
  have hsys : NativeWeakeningPools.representativeSystem native (active flags) e=
      (availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem A := by
    apply congrArg System.mk
    funext j
    exact (CrucialRepresentativeMachine.nativeRepresentative_domainConstraint P hne _ _ _
      (indexedAvailable_represents P hbound raw hraw) flags hclosed j).symm
  rw [hsys] at hcov
  exact hcov

end ImpDichotomy.Complexity.LocalWeakeningMachine
