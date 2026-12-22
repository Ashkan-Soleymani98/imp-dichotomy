import ImpDichotomy.Complexity.CrucialMaskSemantics

/-!
# Actual smaller-program coverage is full native affine-target coverage

Every mask query has the exact retained constraints and unchanged domain
profile. Its polynomial program's fibre calls are interpreted using the
strict maximum-domain recursive hypothesis. Trial coverage is derived,
not supplied as a semantic class-deletion premise.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n N R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

include hw in
theorem full_mask_iff_nativeFull
    (typed : Fin N → ScopedConstraint (Fin n) D) (hscope : ∀ i,(typed i).scope⊆P.vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (hR : ∀ i,(typed i).scope.card≤R)
    (htables : ∀ i,IsSubuniverse (powerOperation w) ((typed i).table : Set ((typed i).scope → D)))
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) (flags : Fin N → Bool) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),query (raw,pack flags pool))=true ↔
      CoverageDeletion.Full (affineTarget w hm raw charts) (nativeFibre w hm P hclosed hne raw hraw)
        (fun i => (nativePool P.vars P.domains typed hscope i).predicate) (active flags) := by
  let Q := selectedInstance P typed hscope flags
  have hQ := full_iff_nativeTarget w hm P hclosed hne raw hraw hw Q.constraints Q.scopes_subset
    (selectedInstance_boundedArity P typed hscope flags hR)
    (selectedInstance_tables_closed P typed hscope flags htables) hmax hproper
    (query (raw,pack flags pool)) (selectedInstance_represents P typed hscope raw hraw pool hreps flags)
    charts solve hIH
  rw [hQ]
  exact forall_congr' fun z => forall_congr' fun _ => exists_congr fun a => and_congr_right fun _ =>
    selectedInstance_native_solutions P typed hscope flags hclosed a

include hw in
theorem full_available_mask_iff_nativeFull (hbound : P.BoundedArity R)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),query (raw,pack flags
      (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)))=true ↔
      CoverageDeletion.Full (affineTarget w hm raw charts) (nativeFibre w hm P hclosed hne raw hraw)
        (fun i => (((LocalWeakeningMachine.poolInstance w P hbound P.domains).domainSystem
          ⟨P.domains,hclosed⟩).constraint i).predicate) (active flags) := by
  apply full_mask_iff_nativeFull w hm hw P hclosed hne raw hraw
    (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.get
    (fun i => (LocalWeakeningMachine.poolInstance w P hbound P.domains).scopes_subset _ (List.get_mem _ i))
    _ (LocalWeakeningMachine.indexedAvailable_represents P hbound raw hraw)
    (fun i => LocalWeakeningMachine.poolInstance_boundedArity P hbound P.domains _ (List.get_mem _ i))
    (fun i => LocalWeakeningMachine.poolInstance_tables_closed P hbound P.domains _ (List.get_mem _ i))
    hmax hproper charts solve hIH flags

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
