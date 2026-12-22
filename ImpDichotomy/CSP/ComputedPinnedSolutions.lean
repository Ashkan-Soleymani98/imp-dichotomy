import ImpDichotomy.CSP.ComputedNonlinkedBounds
import ImpDichotomy.CSP.ScopedSubdirectSolutions

/-!
# Exact pinned satisfiability for actual computed-component queries

Only the original physical instance supplies incidence paths. Pins are
intersected with its original computed components; no consistency premise
is imposed on the pinned instance. Unused pinned declarations are restored
from their explicitly nonempty pins when extending a pruned solution.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

omit [Fintype D] in
theorem solution_values_connected_along_path (P : ScopedInstance (Fin n) D)
    {row : P.vars→D} (hrow : row∈P.Solutions) {x y : P.vars}
    (path : ConstraintPath P.codedInstance x y) :
    P.ValueConnected (x.val,row x) (y.val,row y) := by
  obtain ⟨hsol,hdom⟩ := (P.codedInstance_solution_iff row).mpr hrow
  exact P.coded_pathSupports_valueConnected path (path.supports_of_solution hsol hdom)

theorem rawComputedPinnedInput_satisfiable_iff (P : ScopedInstance (Fin n) D)
    (G : Fin n→Finset D) (hG : ∀ y∈P.vars,G y⊆P.domains y)
    (hGne : ∀ y∈P.vars,(G y).Nonempty) (root : Fin n) {c : D} (hc : c∈P.domains root) :
    (P.rawComputedPinnedInput G root c).Solutions.Nonempty ↔
      ∃ row∈P.Solutions,∀ y : P.vars,row y∈P.computedActiveDomains root c y.val∩G y.val := by
  classical
  let C := fun y => P.computedActiveDomains root c y∩G y
  constructor
  · rintro ⟨row,hrow⟩
    have hactive : row∈(P.computedPinnedInput G root c).Solutions :=
      P.rawComputedPinnedInput_solutions_eq G root c ▸ hrow
    have hCne : (P.withDomains C).NonemptyDomains := by
      intro y hy
      by_cases hyocc : P.Occurs y
      · let y' : P.pruneUnused.vars := ⟨y,(P.mem_activeVariables y).mpr hyocc⟩
        exact ⟨row y',hactive.1 y'⟩
      · obtain ⟨b,hb⟩ := hGne y hy
        refine ⟨b,Finset.mem_inter.mpr ⟨?_,hb⟩⟩
        rw [P.computedActiveDomains_of_not_occurs root y c hyocc]
        exact hG y hy hb
    change row∈(P.withDomains C).pruneUnused.Solutions at hactive
    obtain ⟨full,hfull,_⟩ := (P.withDomains C).solution_extension_of_pruneUnused hCne hactive
    refine ⟨full,⟨?_,hfull.2⟩,hfull.1⟩
    intro y
    exact P.computedActiveDomains_subset root hc y.val (Finset.mem_inter.mp (hfull.1 y)).1
  · rintro ⟨row,hrow,hpins⟩
    have hC : row∈(P.withDomains C).Solutions := ⟨hpins,hrow.2⟩
    have hactive := (P.withDomains C).activeAssignment_solution hC
    exact ⟨_,(P.rawComputedPinnedInput_solutions_eq G root c).symm ▸ hactive⟩

theorem pinned_satisfiable_iff_exists_rawComputedInput (P : ScopedInstance (Fin n) D)
    (G : Fin n→Finset D) (hG : ∀ y∈P.vars,G y⊆P.domains y)
    (hGne : ∀ y∈P.vars,(G y).Nonempty) (hnf : ¬P.IsFragmented)
    {root : Fin n} (hroot : P.Occurs root) :
    (P.withDomains G).Solutions.Nonempty ↔
      ∃ c∈P.domains root,(P.rawComputedPinnedInput G root c).Solutions.Nonempty := by
  classical
  have hrootVars : root∈P.vars := by
    obtain ⟨C,hC,hrootC⟩ := hroot
    exact P.scopes_subset C hC hrootC
  let root' : P.vars := ⟨root,hrootVars⟩
  constructor
  · rintro ⟨row,hrow⟩
    have hold : row∈P.Solutions := ⟨fun y => hG y.val y.property (hrow.1 y),hrow.2⟩
    refine ⟨row root',hold.1 root',
      (P.rawComputedPinnedInput_satisfiable_iff G hG hGne root (hold.1 root')).mpr ?_⟩
    refine ⟨row,hold,?_⟩
    intro y
    refine Finset.mem_inter.mpr ⟨?_,hrow.1 y⟩
    by_cases hy : P.Occurs y.val
    · rw [P.computedActiveDomains_of_occurs root y.val (row root') hy]
      obtain ⟨path⟩ := P.exists_variable_path_of_not_fragmented hnf root' y hroot hy
      exact (P.mem_computedComponentDomains root y.val (row root') (row y)).mpr
        (P.solution_values_connected_along_path hold path)
    · rw [P.computedActiveDomains_of_not_occurs root y.val (row root') hy]
      exact hold.1 y
  · rintro ⟨c,hc,hquery⟩
    obtain ⟨row,hrow,hpins⟩ := (P.rawComputedPinnedInput_satisfiable_iff G hG hGne root hc).mp hquery
    exact ⟨row,⟨fun y => (Finset.mem_inter.mp (hpins y)).2,hrow.2⟩⟩

end ImpDichotomy.CSP.ScopedInstance
