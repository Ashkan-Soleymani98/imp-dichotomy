import ImpDichotomy.CSP.ComponentLinkedCongruences
import ImpDichotomy.CSP.SelectedBinaryPathRedundancy

/-!
# Actual component cycle exclusion in binary T3

Original cruciality rules out any component path joining a selected
constraint's distinct arguments while avoiding that constraint.  Binary
arity, selected-index injectivity, component cycle consistency, and table
rectangularity are derived from the actual construction.  This is the
cycle-exclusion part of the forest argument in Zhuk 9.13 Case 1.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem component_no_avoiding_binary_path (root : Fin m)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    {domains : ∀ x, Set (A x)} (hcr : P.IsCrucial w domains)
    (selected : Fin (F.componentList root).length)
    {i j : ((F.componentSystem root).constraint selected).Index} (hij : i ≠ j)
    (path : ConstraintPath (F.componentSystem root)
      (((F.componentSystem root).constraint selected).scope i)
      (((F.componentSystem root).constraint selected).scope j)) :
    ¬path.Avoids selected := by
  have hcover := (F.componentForkData root).binary_arguments_of_linked_forks
    (fun j => hinj ((F.componentList root).get j)) hlinked selected i j hij
  exact (hcr.constraint ((F.componentList root).get selected)).no_selected_avoiding_binary_path
    (F.componentList root).get (fun _ _ h => (F.componentList_nodup root).get_inj_iff.mp h)
    selected (F.componentSystem_cycle root hcycle) hij hcover
    ((F.componentForkData root).rectangular selected j) (hlinked selected j) path

end ImpDichotomy.CSP.Heterogeneous.ForkData
