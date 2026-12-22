import ImpDichotomy.CSP.ScopedComponentNativeReadback
import ImpDichotomy.CSP.ComputedPinnedSolutions

/-!
# Algebra closure of the actual all-slot computed query domains

At occurring variables the computed profile is the actual finite native
linked component. At unused slots the runtime profile is empty, which is
closed because operation arity is positive. Pins require closure only on
the declared source variables.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ} {w : (Fin r→D)→D}
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ y,IsSubuniverse w (P.domains y : Set D))
    (htables : ∀ C∈P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)))
    (hr : 0<r) (hcycle : P.IsCycleConsistent) (hw : IsIdempotent w)

include hclosed htables hr hcycle hw in
theorem computedActiveDomains_closed {root : Fin n} (hroot : P.Occurs root) {c : D}
    (hc : c∈P.domains root) (y : Fin n) :
    IsSubuniverse w (P.computedActiveDomains root c y : Set D) := by
  by_cases hy : P.Occurs y
  · have hrootVars : root∈P.vars := by
      obtain ⟨C,hC,hrootC⟩ := hroot
      exact P.scopes_subset C hC hrootC
    have hyVars : y∈P.vars := by
      obtain ⟨C,hC,hyC⟩ := hy
      exact P.scopes_subset C hC hyC
    let B : ClosedDomains (X := Fin n) w := ⟨P.domains,hclosed⟩
    let Bs : ClosedDomains (X := P.vars) w := ⟨fun x => P.domains x.val,fun x => hclosed x.val⟩
    have hnative : (P.domainSystem B).PreservedBy (fun x => Bs.operation x) :=
      P.domainSystem_compatible B htables
    have hnativeCycle : (P.domainSystem B).IsPathCycleConsistent :=
      P.domainSystem_pathCycle B hcycle
    let x : P.vars := ⟨root,hrootVars⟩
    let a : (Bs.domains x : Set D) := ⟨c,hc⟩
    let C := (P.domainSystem B).activeLinkedClosedDomains Bs hnative hr hnativeCycle hw x a
    have heq := P.computedActiveDomains_eq_native B rfl x a ⟨y,hyVars⟩
    rw [heq]
    exact C.closed ⟨y,hyVars⟩
  · rw [P.computedActiveDomains_of_not_occurs root y c hy]
    exact hclosed y

include hclosed htables hr hcycle hw in
theorem computedComponentDomains_closed {root : Fin n} (hroot : P.Occurs root) {c : D}
    (hc : c∈P.domains root) (y : Fin n) :
    IsSubuniverse w (P.computedComponentDomains root c y : Set D) := by
  by_cases hy : P.Occurs y
  · rw [←P.computedActiveDomains_of_occurs root y c hy]
    exact P.computedActiveDomains_closed hclosed htables hr hcycle hw hroot hc y
  · rw [P.computedComponentDomains_empty_of_not_occurs root y c hroot hy]
    intro args hargs
    exact False.elim (Finset.notMem_empty _ (hargs ⟨0,hr⟩))

include hclosed htables hr hcycle hw in
theorem rawComputedPinnedInput_domains_closed (G : Fin n→Finset D)
    (hGclosed : ∀ y∈P.vars,IsSubuniverse w (G y : Set D))
    {root : Fin n} (hroot : P.Occurs root) {c : D} (hc : c∈P.domains root) :
    ∀ y,IsSubuniverse w ((P.rawComputedPinnedInput G root c).domains y : Set D) := by
  intro y
  simp only [rawComputedPinnedInput,withDomains,Finset.coe_inter]
  by_cases hy : P.Occurs y
  · have hyVars : y∈P.vars := by
      obtain ⟨C,hC,hyC⟩ := hy
      exact P.scopes_subset C hC hyC
    exact (P.computedComponentDomains_closed hclosed htables hr hcycle hw hroot hc y).inter (hGclosed y hyVars)
  · rw [P.computedComponentDomains_empty_of_not_occurs root y c hroot hy,Finset.coe_empty,Set.empty_inter]
    intro args hargs
    exact hargs ⟨0,hr⟩

include htables in
theorem rawComputedPinnedInput_tables_closed (G : Fin n→Finset D) (root : Fin n) (c : D) :
    ∀ C∈(P.rawComputedPinnedInput G root c).constraints,
      IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)) := htables

end ImpDichotomy.CSP.ScopedInstance
