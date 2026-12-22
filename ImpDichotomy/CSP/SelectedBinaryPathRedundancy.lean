import ImpDichotomy.CSP.BinaryPathRedundancy
import ImpDichotomy.CSP.SystemConstraintSelections

/-!
# Avoiding paths in a component contradict original cruciality

Linked-fork equality is required only in the selected subsystem.  Its
cycle consistency follows from the original system when used for an
actual component.  Original cruciality and the injective index selection
then rule out an avoiding path there, without requiring the whole
original instance to have the component's linked congruence.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m l k : ℕ} {P : System X A m}
  [∀ j, DecidableEq (P.constraint j).Index]

theorem System.IsCrucialConstraint.no_selected_avoiding_binary_path
    {w : ∀ x, (Fin k → A x) → A x} {domains : ∀ x, Set (A x)}
    (indices : Fin l → Fin m) (hinj : Function.Injective indices) (selected : Fin l)
    (hc : P.IsCrucialConstraint w domains (indices selected))
    (hcycle : (P.selectConstraints indices).IsPathCycleConsistent)
    {i j : (P.constraint (indices selected)).Index} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j)
    (hrect : RectangularAt (P.constraint (indices selected)).relation j)
    (hlinked : (P.selectConstraints indices).LinkedPairs
        ((P.constraint (indices selected)).scope j) ((P.constraint (indices selected)).scope j) =
      coordinateFork (P.constraint (indices selected)).relation j)
    (path : ConstraintPath (P.selectConstraints indices)
      ((P.constraint (indices selected)).scope i) ((P.constraint (indices selected)).scope j)) :
    ¬path.Avoids selected := by
  intro havoid
  obtain ⟨a, ha, hdomains⟩ := hc.weakened_solution
  have hother : ∀ r : Fin l, r ≠ selected →
      ((P.selectConstraints indices).constraint r).Satisfies a := by
    intro r hr
    exact ha.1 (indices r) (fun h => hr (hinj h))
  have hp := path.supports_of_other_constraints selected a hother havoid
  have hselected := (P.selectConstraints indices).satisfies_binary_of_path hcycle selected
    hij hcover hrect hlinked path a hp
  have hfull : a ∈ P.restrictedSolutions domains := by
    refine ⟨?_, hdomains⟩
    intro r
    by_cases hr : r = indices selected
    · exact hr.symm ▸ hselected
    · exact ha.1 r hr
  rw [hc.unsatisfiable] at hfull
  exact hfull

end ImpDichotomy.CSP.Heterogeneous
