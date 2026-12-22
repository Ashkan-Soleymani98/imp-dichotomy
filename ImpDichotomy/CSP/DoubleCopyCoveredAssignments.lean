import ImpDichotomy.CSP.OpenGadgetOriginalRows
import ImpDichotomy.CSP.CoveredOptimalTransport

/-!
# Actual old and prime solutions of the fully covered component

An actual after-cover double-copy assignment satisfies every original Ω
row and every copied Ω′ row. The latter are literal original tables or
their canonical covers; both are contained in the fully covered Ω table.
Thus both readbacks are actual covered-component solutions. At a variable
outside MinVar their values are exactly equal. This retains the selected
after-cover certificate needed by the source-9.13 path argument; an
arbitrary open-gadget assignment is not silently treated as such a row.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem component_constraintCover (root : Fin m) (j : Fin (F.componentList root).length) :
    (F.componentForkData root).constraintCover j=F.constraintCover ((F.componentList root).get j) := rfl

theorem old_component_solution_of_system (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (a : ∀ y,A (parent F root y)) (ha : a∈(system F root hk hcycle tables).Solutions) :
    oldRead F root a∈(F.componentSystem root).Solutions := by
  have hall := (ConstraintList.solutions_iff _ a).mp ha
  intro j
  have h := (original_satisfies_iff F root ((F.componentList root).get j) a).mp
    (hall _ (original_mem F root hk hcycle tables _))
  rw [if_pos (List.get_mem _ j)] at h
  exact h

theorem old_covered_component_solution_of_system (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (a : ∀ y,A (parent F root y)) (ha : a∈(system F root hk hcycle tables).Solutions) :
    oldRead F root a∈(F.componentForkData root).coveredSystem.Solutions := by
  intro j
  exact ((F.componentForkData root).constraintCover_strict j).le
    (old_component_solution_of_system F root hk hcycle tables a ha j)

theorem prime_covered_component_solution_of_system (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (htables : ∀ j,tables j⊆F.constraintCover ((F.componentList root).get j))
    (a : ∀ y,A (parent F root y)) (ha : a∈(system F root hk hcycle tables).Solutions) :
    read F root 0 a∈(F.componentForkData root).coveredSystem.Solutions := by
  have hall := (ConstraintList.solutions_iff _ a).mp ha
  intro j
  have h := (copied_satisfies_iff F root tables j a).mp
    (hall _ (copied_mem F root hk hcycle tables j))
  exact htables j h

theorem prefixTables_le_cover (root : Fin m) (n : ℕ) (j : Fin (F.componentList root).length) :
    prefixTables F root n j⊆F.constraintCover ((F.componentList root).get j) := by
  unfold prefixTables coveredTables
  split_ifs
  · exact Set.Subset.refl _
  · exact (F.constraintCover_strict _).le

theorem prefix_prime_covered_component_solution (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (n : ℕ)
    (a : ∀ y,A (parent F root y)) (ha : a∈(prefixSystem F root hk hcycle n).Solutions) :
    read F root 0 a∈(F.componentForkData root).coveredSystem.Solutions :=
  prime_covered_component_solution_of_system F root hk hcycle _ (prefixTables_le_cover F root n) a ha

theorem reads_agree_of_not_minVariable (root : Fin m)
    (a : ∀ y,A (parent F root y)) {z : X} (hz : z∉F.componentMinVariables root) :
    oldRead F root a z=read F root 0 a z := (read_other F root 0 a hz).symm

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
