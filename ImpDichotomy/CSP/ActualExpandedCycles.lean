import ImpDichotomy.CSP.CrucialNormalization
import ImpDichotomy.CSP.ExpandedCoverPaths

/-!
# Actual copied-variable cycle consistency and crucialization

A path in the copied system has an actual parent-identified path.  A
coherent support for the latter reflects to a support for the former.
Combined with the proved source skeleton construction, this proves actual
path-cycle consistency for expanded coverings, not just their identified
parent system.  The actual crucialization theorem therefore yields an
actual cycle-consistent crucial normalized instance.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {m l k : ℕ}
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}

namespace ConstraintPath

def pushForward (parent : Y → X) {Q : System Y (fun y => A (parent y)) l} :
    {y y' : Y} → ConstraintPath Q y y' →
      ConstraintPath (System.pushForward (A := A) parent Q) (parent y) (parent y')
  | _, _, .nil y => .nil (parent y)
  | _, _, .step j i i' => ConstraintPath.step
      (P := System.pushForward (A := A) parent Q) j i i'
  | _, _, .transport e => .transport (congrArg parent e)
  | _, _, .append p q => .append (p.pushForward parent) (q.pushForward parent)

theorem supports_of_pushForward {y y' : Y} (path : ConstraintPath Q y y')
    {a : A (parent y)} {b : A (parent y')}
    (hab : (path.pushForward parent).Supports a b) : path.Supports a b := by
  induction path with
  | nil => exact hab
  | transport e =>
      change castValue (congrArg parent e) a = b at hab
      rw [castValue_comp parent e] at hab
      exact hab
  | step j i i' =>
      obtain ⟨t, ht, hcoh, hai, haj⟩ := hab
      refine ⟨t, ht, ?_, hai, haj⟩
      intro u v e
      have h : castValue (A := A) (congrArg parent e) (t u) = t v :=
        hcoh u v (congrArg parent e)
      rw [castValue_comp parent e] at h
      exact h
  | append p q ihp ihq =>
      obtain ⟨c, hac, hcb⟩ := hab
      exact ⟨c, ihp hac, ihq hcb⟩

end ConstraintPath

/-- Identification with parents may impose stronger tuple coherence; a
support satisfying it is still an actual copied-system path support. -/
theorem System.pathCycleConsistent_of_pushForward
    (hcycle : (System.pushForward (A := A) parent Q).IsPathCycleConsistent) :
    Q.IsPathCycleConsistent := by
  intro y a path
  exact path.supports_of_pushForward (hcycle (parent y) a (path.pushForward parent))

theorem ExpandedCovering.path_cycle [∀ x, Nonempty (A x)] {P : System X A m}
    (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) : Q.IsPathCycleConsistent :=
  System.pathCycleConsistent_of_pushForward (hcover.pushForward_cycle hinj hcycle)

/-- Actual T1 in the cycle-consistent normalized setting.  False-nullary
feasibility remains a separate explicit check, as in the underlying native
path-cycle definition. -/
theorem System.exists_cycle_crucial_expanded [Fintype X] [DecidableEq X] [∀ x, Finite (A x)]
    (P : System X A m) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent)
    (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty)
    (hunsat : P.restrictedSolutions D = ∅) :
    ∃ n : ℕ, ∃ R : NormalizedSystem X A n,
      ExpandedCovering P id R.system ∧ R.system.IsCrucial w D ∧
      R.system.IsPathCycleConsistent ∧ ∀ j, (R.system.constraint j).Compatible w := by
  classical
  letI (x : X) : Nonempty (A x) := ⟨Classical.choose (hD x)⟩
  obtain ⟨n, R, hcover, hcr, hclosed⟩ := P.exists_crucial_expanded w hP D hD hunsat
  exact ⟨n, R, hcover, hcr, hcover.path_cycle hinj hcycle, hclosed⟩

end ImpDichotomy.CSP.Heterogeneous
