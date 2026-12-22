import ImpDichotomy.CSP.ComponentLinkTables
import ImpDichotomy.CSP.BinaryComponentCopyUnsat

/-!
# The complete actual finite T3 instance

Every copied component table is its actual least compatible cover; every
new binary link is generated from the actual outside congruences and the
proved common optimal congruence.  The assembled instance is compatible
and an expanded covering, without a supplied link-list or preservation
premise.  Data still use classical finite choices; no runtime claim is
made for this semantic construction.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

theorem ComponentCopy.entry_mem_of_solution (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (ComponentCopy.Link (A := A) selected))
    {a : ∀ y, A (ComponentCopy.parent selected y)}
    (ha : a ∈ (ComponentCopy.system P selected component covers links).Solutions)
    (entry : ComponentCopy.Link (A := A) selected) (he : entry ∈ links) :
    (a (.inl entry.1.val), a (.inr entry.1)) ∈ entry.2 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
  exact ((ComponentCopy.system_solutions_iff P selected component covers links a).mp ha).2.2 j

namespace ForkData

variable [Fintype X] {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def thirdCoverSystem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) :
    System (ComponentCopy.Variable (F.componentMinVariables root))
      (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y))
      (m + (F.componentList root).length + (F.componentLinks root hk hcycle).length) :=
  F.componentCopySystem (F.componentMinVariables root) (F.componentList root) (F.componentLinks root hk hcycle)

theorem thirdCoverSystem_expanded (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P (ComponentCopy.parent (F.componentMinVariables root))
      (F.thirdCoverSystem root hk hcycle) := by
  apply F.componentCopySystem_expandedCovering _ _ _ hinj
  intro j a
  exact (F.componentLinks_valid root hk hcycle _ (List.get_mem _ _)).1 a

theorem thirdCoverSystem_compatible (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) :
    ∀ j, ((F.thirdCoverSystem root hk hcycle).constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)) := by
  apply F.componentCopySystem_compatible
  intro j
  exact (F.componentLinks_valid root hk hcycle _ (List.get_mem _ _)).2

theorem thirdCover_solution_cover_pair (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    {a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)}
    (ha : a ∈ (F.thirdCoverSystem root hk hcycle).Solutions)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint ∉ F.componentConstraints root) :
    (a (.inl x.val), a (.inr x)) ∈ chosenStableCover (F.irreducibleAt p) :=
  ComponentCopy.entry_mem_of_solution P _ _ F.constraintCover (F.componentLinks root hk hcycle)
    ha ⟨x, chosenStableCover (F.irreducibleAt p)⟩ (F.componentLinks_contains_cover root hk hcycle x p hp)

theorem thirdCover_solution_optimal_pair (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    {a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)}
    (ha : a ∈ (F.thirdCoverSystem root hk hcycle).Solutions)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint ∉ F.componentConstraints root)
    (hbad : ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val ≤
      F.congruenceAt p) :
    (F.componentOptimalCongruence root x).setoid.r (a (.inl x.val)) (a (.inr x)) :=
  ComponentCopy.entry_mem_of_solution P _ _ F.constraintCover (F.componentLinks root hk hcycle)
    ha ⟨x, congruencePairs (F.componentOptimalCongruence root x)⟩
      (F.componentLinks_contains_optimal root hk hcycle x p hp hbad)

theorem thirdCover_binary_unsatisfiable (root : Fin m) (hk : 0 < k)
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
    (hminne : (F.componentMinVariables root).Nonempty) :
    (F.thirdCoverSystem root hk hcycle).restrictedSolutions
      (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y)) = ∅ :=
  F.binary_component_copy_unsatisfiable root hk hcycle hinj hlinked hadj hone hcr hminne
    (F.componentLinks root hk hcycle)

end ForkData
end ImpDichotomy.CSP.Heterogeneous
