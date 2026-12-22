import ImpDichotomy.CSP.CriticalBinarySaturation
import ImpDichotomy.CSP.LinkedComponentDomains
import ImpDichotomy.CSP.CrucialInstances

/-!
# Actual avoiding paths make a binary Case 1 constraint redundant

Cycle consistency supplies one row on the selected edge.  The alternative
path links its far endpoint to the prescribed value, and linked-fork
equality plus rectangularity repairs that row.  Consequently a crucial
binary constraint admits no path between its endpoints that avoids it.
This is the forest argument in Zhuk 9.13's all-MinVar subcase.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}

def ConstraintPath.Avoids (selected : Fin m) :
    {x y : X} → ConstraintPath P x y → Prop
  | _, _, .nil _ => True
  | _, _, .transport _ => True
  | _, _, .step j _ _ => j ≠ selected
  | _, _, .append p q => p.Avoids selected ∧ q.Avoids selected

theorem ConstraintPath.supports_of_other_constraints (selected : Fin m) (a : ∀ x, A x)
    (ha : ∀ j, j ≠ selected → (P.constraint j).Satisfies a)
    {x y : X} (path : ConstraintPath P x y) :
    path.Avoids selected → path.Supports (a x) (a y) := by
  induction path with
  | nil => intro _; rfl
  | transport h => intro _; cases h; rfl
  | step j i i' =>
      intro havoid
      refine ⟨fun q => a ((P.constraint j).scope q), ha j havoid, ?_, rfl, rfl⟩
      intro q q' h
      exact castValue_assignment h a
  | append p q ihp ihq =>
      intro havoid
      exact ⟨_, ihp havoid.1, ihq havoid.2⟩

variable [∀ j, DecidableEq (P.constraint j).Index]

theorem System.path_endpoint_in_binary_constraint (hcycle : P.IsPathCycleConsistent)
    (selected : Fin m) {i j : (P.constraint selected).Index} (hij : i ≠ j)
    (hrect : RectangularAt (P.constraint selected).relation j)
    (hlinked : P.LinkedPairs ((P.constraint selected).scope j) ((P.constraint selected).scope j) =
      coordinateFork (P.constraint selected).relation j)
    (path : ConstraintPath P ((P.constraint selected).scope i) ((P.constraint selected).scope j))
    {a : A ((P.constraint selected).scope i)} {b : A ((P.constraint selected).scope j)}
    (hp : path.Supports a b) : (a, b) ∈ binaryProjection (P.constraint selected).relation i j := by
  obtain ⟨z, ⟨t, ht, _, hti, htj⟩, hback⟩ := hcycle _ a
    ((ConstraintPath.step selected i j).append path.reverse)
  have hlink : (z, b) ∈ P.LinkedPairs ((P.constraint selected).scope j) ((P.constraint selected).scope j) :=
    ⟨path.reverse.append path, a, hback, hp⟩
  have hfork : (t j, b) ∈ coordinateFork (P.constraint selected).relation j := by
    rw [htj]
    exact hlinked ▸ hlink
  exact ⟨Function.update t j b, hrect t ht b hfork,
    (Function.update_of_ne hij _ _).trans hti, Function.update_self _ _ _⟩

theorem System.satisfies_binary_of_path (hcycle : P.IsPathCycleConsistent)
    (selected : Fin m) {i j : (P.constraint selected).Index} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j)
    (hrect : RectangularAt (P.constraint selected).relation j)
    (hlinked : P.LinkedPairs ((P.constraint selected).scope j) ((P.constraint selected).scope j) =
      coordinateFork (P.constraint selected).relation j)
    (path : ConstraintPath P ((P.constraint selected).scope i) ((P.constraint selected).scope j))
    (a : ∀ x, A x) (hp : path.Supports (a ((P.constraint selected).scope i))
      (a ((P.constraint selected).scope j))) : (P.constraint selected).Satisfies a := by
  apply (mem_iff_mem_binaryProjection hcover _).mpr
  exact P.path_endpoint_in_binary_constraint hcycle selected hij hrect hlinked path hp

theorem System.IsCrucialConstraint.no_avoiding_binary_path
    {w : ∀ x, (Fin k → A x) → A x} {domains : ∀ x, Set (A x)} {selected : Fin m}
    (hc : P.IsCrucialConstraint w domains selected) (hcycle : P.IsPathCycleConsistent)
    {i j : (P.constraint selected).Index} (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j)
    (hrect : RectangularAt (P.constraint selected).relation j)
    (hlinked : P.LinkedPairs ((P.constraint selected).scope j) ((P.constraint selected).scope j) =
      coordinateFork (P.constraint selected).relation j)
    (path : ConstraintPath P ((P.constraint selected).scope i) ((P.constraint selected).scope j)) :
    ¬path.Avoids selected := by
  intro havoid
  obtain ⟨a, ha, hdomains⟩ := hc.weakened_solution
  have hp := path.supports_of_other_constraints selected a ha.1 havoid
  have hselected := P.satisfies_binary_of_path hcycle selected hij hcover hrect hlinked path a hp
  have hfull : a ∈ P.restrictedSolutions domains := by
    refine ⟨?_, hdomains⟩
    intro j
    by_cases hj : j = selected
    · exact hj.symm ▸ hselected
    · exact ha.1 j hj
  rw [hc.unsatisfiable] at hfull
  exact hfull

end ImpDichotomy.CSP.Heterogeneous
