import ImpDichotomy.Complexity.MaintainedCrucialPoolCoverage

/-! # The all-enabled actual weakening pool has exactly the source coverage -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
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

include hw hclosed hne htables hmax hproper hIH

theorem initial_available_full_iff :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),query
      (raw,pack (fun _ => true) (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)))=true ↔
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=true := by
  rw [full_available_mask_iff_nativeFull w hm hw P hclosed hne raw hraw hbound hmax hproper charts solve hIH,
    full_iff_nativeTarget w hm P hclosed hne raw hraw hw P.constraints P.scopes_subset hbound htables
      hmax hproper raw hraw charts solve hIH]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  have hpool : a∈((LocalWeakeningMachine.poolInstance w P hbound P.domains).domainSystem
      ⟨P.domains,hclosed⟩).Solutions ↔ a∈(P.domainSystem ⟨P.domains,hclosed⟩).Solutions :=
    ((LocalWeakeningMachine.poolInstance w P hbound P.domains).domainSystem_solutions_iff
      ⟨P.domains,hclosed⟩ a).trans
        (LocalWeakeningMachine.poolInstance_solutions_iff P hbound ⟨P.domains,hclosed⟩ htables a)
  constructor
  · intro h
    apply hpool.mp
    intro i
    exact h i ((mem_active _ _).mpr rfl)
  · intro h i _
    exact hpool.mpr h i

theorem initial_available_notFull
    (hbad : CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=false) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),query
      (raw,pack (fun _ => true) (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)))=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hs := (initial_available_full_iff w hm hw P hclosed hne hbound htables hmax hproper raw hraw charts solve hIH).mp h
  rw [hbad] at hs
  cases hs

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
