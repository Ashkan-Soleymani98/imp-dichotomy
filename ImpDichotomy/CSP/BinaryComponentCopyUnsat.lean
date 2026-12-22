import ImpDichotomy.CSP.BinaryLeafContradiction
import ImpDichotomy.CSP.ComponentAnchorRecovery

/-!
# Both binary subcases of Zhuk 9.13, Case 1

If every component variable is in MinVar, the actual finite leaf and
reduced repair contradict cruciality.  Otherwise an unchanged anchor
recovers the original restricted solution from any copied one.  Minimal
congruence adjacency is needed only at actual component variables, as in
the source; no global adjacency, path, class-matching, or solver premise
is supplied.  The extra T3 links can be arbitrary in this binary case.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem binary_component_copy_unsatisfiable (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (hadj : ∀ r : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint r).Index,
        ∀ c ∈ F.firstCharacteristic (((F.componentSystem root).constraint r).scope i),
          ∀ d ∈ F.firstCharacteristic (((F.componentSystem root).constraint r).scope i), AreAdjacent c d)
    {domains : ∀ x, Set (A x)} (hone : P.IsOneConsistentOn domains) (hcr : P.IsCrucial w domains)
    (hminne : (F.componentMinVariables root).Nonempty)
    (links : List (ComponentCopy.Link (A := A) (F.componentMinVariables root))) :
    (F.componentCopySystem (F.componentMinVariables root) (F.componentList root) links).restrictedSolutions
      (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y)) = ∅ := by
  classical
  let selected := F.componentMinVariables root
  obtain ⟨x₀, hx₀⟩ := hminne
  obtain ⟨p₀, hp₀, _⟩ := (F.mem_componentMinVariables root x₀).mp hx₀
  obtain ⟨q₀, _⟩ := F.componentList_occurrence_preimage root p₀ hp₀
  by_cases hall : ∀ r : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint r).Index,
        ((F.componentSystem root).constraint r).scope i ∈ selected
  · exact (F.component_all_min_variables_impossible root hk hcycle hinj hlinked hadj hone hcr
      q₀.val.constraint q₀.val.argument hall).elim
  · push_neg at hall
    obtain ⟨rAnchor, iAnchor, hnot⟩ := hall
    let z := ((F.componentSystem root).constraint rAnchor).scope iAnchor
    let anchor : OccurrenceAt P z :=
      OccurrenceAt.argument P ((F.componentList root).get rAnchor) iAnchor
    have hanchor : anchor.val.constraint ∈ F.componentConstraints root :=
      (F.mem_componentList root _).mp (List.get_mem _ _)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hrows := (ComponentCopy.system_solutions_iff P selected (F.componentList root)
      F.constraintCover links a).mp ha.1
    have hfull : ComponentCopy.oldRead selected a ∈ P.restrictedSolutions domains := by
      refine ⟨?_, fun x => ha.2 (.inl x)⟩
      intro j
      by_cases hj : j ∈ F.componentList root
      · have h := hrows.1 j
        rw [if_pos hj] at h
        exact h
      · have hright := hrows.1 j
        rw [if_neg hj] at hright
        apply (P.constraint j).satisfies_of_coordinateForks (F.rectangular j) hright
        intro i
        let x := (P.constraint j).scope i
        change (ComponentCopy.copyRead selected a x, ComponentCopy.oldRead selected a x) ∈
          coordinateFork (P.constraint j).relation i
        by_cases hx : x ∈ selected
        · obtain ⟨p, hp, hminp⟩ := (F.mem_componentMinVariables root x).mp hx
          obtain ⟨q, _⟩ := F.componentList_occurrence_preimage root p hp
          have hadjx : ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d := by
            exact q.property ▸ hadj q.val.constraint q.val.argument
          have hrelated := F.componentCopy_successor_related_of_anchor root hk hcycle hinj hlinked
            selected links anchor hanchor hnot p hp ha.1
          have hle := F.successor_le_outside_of_linked_forks root hk hcycle hlinked
            p (OccurrenceAt.argument P j i) hp hminp hadjx (fun h => hj ((F.mem_componentList root j).mpr h))
          rw [F.component_congruenceAt_eq_linked root hk hcycle hlinked p hp] at hle
          exact (F.congruenceAt (OccurrenceAt.argument P j i)).setoid.symm (hle _ _ hrelated)
        · rw [ComponentCopy.copyRead_other selected a hx]
          exact coordinateFork_refl (F.subdirect j) i (a (.inl x))
    rw [(hcr.constraint ((F.componentList root).get q₀.val.constraint)).unsatisfiable] at hfull
    exact hfull

end ImpDichotomy.CSP.Heterogeneous.ForkData
