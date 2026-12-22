import ImpDichotomy.Complexity.MaintainedCrucialCertificate
import ImpDichotomy.Complexity.AvailableRepresentativeCoverage

/-! # All-target replacement coverage for the exact flags of the actual final run -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem actual_flags_native_coverage (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hflags : (crucialState w hm R charts solve raw).2.2=
      pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)) :
    CoverageDeletion.Upward Finset.univ (active flags)
      (poolLe (List.ofFn P.domains) (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)) ∧
    ∀ i,CoverageDeletion.Minimal (active flags)
      (poolLe (List.ofFn P.domains) (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)) i →
      CoverageDeletion.Full (affineTarget w hm raw charts) (nativeFibre w hm P hclosed hne raw hraw)
        (fun j => (((LocalWeakeningMachine.poolInstance w P hbound P.domains).domainSystem
          ⟨P.domains,hclosed⟩).constraint j).predicate)
        (CoverageDeletion.remove (active flags)
          (poolLe (List.ofFn P.domains) (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)) i) := by
  obtain ⟨next,hnext,hup,_,htrials⟩ := LocalWeakeningMachine.representative_run_spec (w := w) P hbound raw hraw
    (namedProbes w hm (charts,raw)) solve
  have hpack : pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)=
      pack next (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) := hflags.symm.trans hnext
  have heq : flags=next := funext (fun i => congrArg Prod.fst (congrFun (List.ofFn_injective hpack) i))
  subst next
  refine ⟨hup,?_⟩
  intro i hi
  have hf := (full_available_mask_iff_nativeFull w hm hw P hclosed hne raw hraw hbound hmax hproper charts solve hIH
    (removeFlags (List.ofFn P.domains) (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) flags i)).mp (htrials i hi)
  simpa only [active_removeFlags] using hf

theorem actual_flags_afterWeakening_coverage (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hflags : (crucialState w hm R charts solve raw).2.2=
      pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw))
    (selected : Fin (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).constraints.length)
    (z : LinearSolutionImage.Space w hm raw) (hz : z∈affineTarget w hm raw charts) :
    ∃ a∈nativeFibre w hm P hclosed hne raw hraw z,
      a∈((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
        ⟨P.domains,hclosed⟩).solutionsAfterWeakening (P.domainOperations ⟨P.domains,hclosed⟩) selected := by
  obtain ⟨hup,hfull⟩ := actual_flags_native_coverage w hm hw P hclosed hne hbound hmax hproper raw hraw charts solve hIH flags hflags
  exact LocalWeakeningMachine.availableRepresentatives_afterWeakening_coverage P hbound hclosed hne raw hraw flags hup
    (affineTarget w hm raw charts) (nativeFibre w hm P hclosed hne raw hraw) hfull selected z hz

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
