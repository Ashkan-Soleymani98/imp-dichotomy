import ImpDichotomy.Complexity.CrucialRepresentativeRun
import ImpDichotomy.Complexity.MaintainedCrucialFibres

/-! # Native solution and algebra guards for every actual pool mask -/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open Algebra Algorithm CSP.ScopedInstance CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {n N R r : ℕ} {w : (Fin r → D) → D}

theorem selectedInstance_native_solutions (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope⊆P.vars) (flags : Fin N → Bool)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (a : ∀ x : P.vars,(P.domains x.val : Set D)) :
    a∈((selectedInstance P typed hscopes flags).domainSystem ⟨P.domains,hclosed⟩).Solutions ↔
      CoverageDeletion.Holds (active flags) (fun i => (nativePool P.vars P.domains typed hscopes i).predicate) a := by
  rw [(selectedInstance P typed hscopes flags).domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a]
  change (fun x => (a x).val)∈(selectedInstance P typed hscopes flags).Solutions ↔ _
  rw [selectedInstance_solutions]
  constructor
  · rintro ⟨_,ha⟩ i hi
    exact ha i ((mem_active flags i).mp hi)
  · intro ha
    exact ⟨fun x => (a x).property,fun i hi => ha i ((mem_active flags i).mpr hi)⟩

theorem selectedInstance_boundedArity (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope⊆P.vars) (flags : Fin N → Bool)
    (hR : ∀ i,(typed i).scope.card≤R) : (selectedInstance P typed hscopes flags).BoundedArity R := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact hR i

theorem selectedInstance_tables_closed (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope⊆P.vars) (flags : Fin N → Bool)
    (ht : ∀ i,IsSubuniverse (powerOperation w) ((typed i).table : Set ((typed i).scope → D))) :
    ∀ c∈(selectedInstance P typed hscopes flags).constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)) := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact ht i

end ImpDichotomy.Complexity.CrucialMaskMachine
