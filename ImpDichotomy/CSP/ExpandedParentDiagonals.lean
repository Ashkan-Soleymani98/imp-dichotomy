import ImpDichotomy.CSP.ActualExpandedCycles

/-!
# Actual diagonal paths between copies of the same parent

Parent identification turns the displayed path into a loop after one
equality transport. Source cycle consistency supplies its support, and
the actual copied-path reflection returns the requested endpoint values.
This is the path-gluing mechanism in the irreducibility part of Zhuk 6.1.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} [∀ x, Nonempty (A x)] {m l : ℕ}
    {P : System X A m} {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}

theorem ExpandedCovering.path_supports_parent_diagonal
    (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) (hcycle : P.IsPathCycleConsistent)
    {y y' : Y} (path : ConstraintPath Q y y') (e : parent y = parent y') (a : A (parent y)) :
    path.Supports a (castValue e a) := by
  have hidentified := hcover.pushForward_cycle hinj hcycle
  have hloop := hidentified (parent y) a
    ((path.pushForward parent).append (ConstraintPath.transport e.symm))
  obtain ⟨b, hab, hba⟩ := hloop
  have hb : b = castValue e a := by
    have h := congrArg (castValue e) hba
    simpa only [castValue_symm_right] using h
  apply path.supports_of_pushForward
  exact hb ▸ hab

end ImpDichotomy.CSP.Heterogeneous
