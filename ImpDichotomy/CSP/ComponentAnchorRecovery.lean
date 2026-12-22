import ImpDichotomy.CSP.ComponentLinkedCongruences
import ImpDichotomy.CSP.ComponentCoverSystems
import ImpDichotomy.CSP.RectangularRowReplacement

/-!
# Recovery from the unchanged anchor in binary T3

This is the nonempty `Var(Ω) \ MinVar(Ω,Θ)` subcase of Zhuk 9.13 Case 1.
Both the component and its copies are the actual finite systems.  Native
connectedness supplies the paths, while the least covers supply the
successor-class matching; neither is an input solver principle.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem componentCopy_successor_related_of_anchor (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (selected : Finset X) (links : List (ComponentCopy.Link (A := A) selected))
    {z x : X} (anchor : OccurrenceAt P z)
    (hanchor : anchor.val.constraint ∈ F.componentConstraints root) (hz : z ∉ selected)
    (p : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    {a : ∀ y, A (ComponentCopy.parent selected y)}
    (ha : a ∈ (F.componentCopySystem selected (F.componentList root) links).Solutions) :
    (congruenceSuccessor ((F.componentForkData root).linkedCongruence hk
      (F.componentSystem_cycle root hcycle) x)).setoid.r
        (ComponentCopy.oldRead selected a x) (ComponentCopy.copyRead selected a x) := by
  obtain ⟨q₀, _⟩ := F.componentList_occurrence_preimage root anchor hanchor
  obtain ⟨q, _⟩ := F.componentList_occurrence_preimage root p hp
  obtain ⟨route⟩ := (F.componentForkData root).at_route_of_connected
    (F.componentForkData_connected root) q₀ q
  have hrows := (ComponentCopy.system_solutions_iff P selected (F.componentList root)
    F.constraintCover links a).mp ha
  have hleft : ComponentCopy.oldRead selected a ∈ (F.componentSystem root).Solutions := by
    intro j
    have h := hrows.1 ((F.componentList root).get j)
    rw [if_pos (List.get_mem _ _)] at h
    exact h
  have hright : ∀ j : Fin (F.componentList root).length,
      (fun i => ComponentCopy.copyRead selected a (((F.componentSystem root).constraint j).scope i)) ∈
        (F.componentForkData root).constraintCover j := hrows.2.1
  apply (F.componentForkData root).linked_successor_related_of_anchor hk
    (F.componentSystem_cycle root hcycle) (fun j => hinj ((F.componentList root).get j)) hlinked
    (ComponentCopy.oldRead selected a) (ComponentCopy.copyRead selected a) hleft hright route.path
  exact (ComponentCopy.copyRead_other selected a hz).symm

theorem componentCopy_oldRead_solution_of_anchor [Fintype X]
    (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (hadj : ∀ x, ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (links : List (ComponentCopy.Link (A := A) (F.componentMinVariables root)))
    {z : X} (anchor : OccurrenceAt P z)
    (hanchor : anchor.val.constraint ∈ F.componentConstraints root)
    (hz : z ∉ F.componentMinVariables root)
    {a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)}
    (ha : a ∈ (F.componentCopySystem (F.componentMinVariables root) (F.componentList root) links).Solutions) :
    ComponentCopy.oldRead (F.componentMinVariables root) a ∈ P.Solutions := by
  let selected := F.componentMinVariables root
  have hrows := (ComponentCopy.system_solutions_iff P selected (F.componentList root)
    F.constraintCover links a).mp ha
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
      have hrelated := F.componentCopy_successor_related_of_anchor root hk hcycle hinj hlinked
        selected links anchor hanchor hz p hp ha
      have hle := F.successor_le_outside_of_linked_forks root hk hcycle hlinked
        p (OccurrenceAt.argument P j i) hp hminp (hadj x) (fun h => hj ((F.mem_componentList root j).mpr h))
      rw [F.component_congruenceAt_eq_linked root hk hcycle hlinked p hp] at hle
      exact (F.congruenceAt (OccurrenceAt.argument P j i)).setoid.symm (hle _ _ hrelated)
    · rw [ComponentCopy.copyRead_other selected a hx]
      exact coordinateFork_refl (F.subdirect j) i (a (.inl x))

theorem componentCopy_oldRead_restricted_solution_of_anchor [Fintype X]
    (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (hadj : ∀ x, ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (links : List (ComponentCopy.Link (A := A) (F.componentMinVariables root)))
    {z : X} (anchor : OccurrenceAt P z)
    (hanchor : anchor.val.constraint ∈ F.componentConstraints root)
    (hz : z ∉ F.componentMinVariables root) (domains : ∀ x, Set (A x))
    {a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)}
    (ha : a ∈ (F.componentCopySystem (F.componentMinVariables root) (F.componentList root) links).restrictedSolutions
      (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y))) :
    ComponentCopy.oldRead (F.componentMinVariables root) a ∈ P.restrictedSolutions domains := by
  refine ⟨F.componentCopy_oldRead_solution_of_anchor root hk hcycle hinj hlinked hadj links
    anchor hanchor hz ha.1, ?_⟩
  intro x
  exact ha.2 (.inl x)

theorem componentCopy_unsatisfiable_of_anchor [Fintype X]
    (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (hadj : ∀ x, ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (links : List (ComponentCopy.Link (A := A) (F.componentMinVariables root)))
    {z : X} (anchor : OccurrenceAt P z)
    (hanchor : anchor.val.constraint ∈ F.componentConstraints root)
    (hz : z ∉ F.componentMinVariables root) (domains : ∀ x, Set (A x))
    (hunsat : P.restrictedSolutions domains = ∅) :
    (F.componentCopySystem (F.componentMinVariables root) (F.componentList root) links).restrictedSolutions
      (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := F.componentCopy_oldRead_restricted_solution_of_anchor root hk hcycle hinj hlinked hadj
    links anchor hanchor hz domains ha
  rw [hunsat] at h
  exact h

end ImpDichotomy.CSP.Heterogeneous.ForkData
