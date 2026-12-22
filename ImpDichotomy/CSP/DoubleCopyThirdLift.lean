import ImpDichotomy.CSP.DoubleCopyCovering
import ImpDichotomy.CSP.ThirdCoverSystems

/-!
# An actual T3 solution lifts to the fully covered auxiliary instance

Primed, double-primed, and auxiliary names receive the same corresponding
T3 copy value.  Congruence links are reflexive, and the cover/optimal links
are the actual generated T3 constraints.  Hence unsatisfiability after
all cover replacements already proves unsatisfiability of actual T3.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

theorem chosenStableCover_eq_of_congruence_eq {D : Type} {k : ℕ} {w : (Fin k → D) → D}
    [Finite D] {c d : OperationCongruence w} (heq : c = d)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) :
    chosenStableCover hc = chosenStableCover hd := by
  cases heq
  rfl

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def liftThirdAssignment (root : Fin m)
    (a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)) :
    ∀ z, A (parent F root z)
  | .inl x => a (.inl x)
  | .inr (.inl (_, x)) => a (.inr x)
  | .inr (.inr j) => a (.inr ((F.outsideRecords root).get j).1)

omit [DecidableEq X] in
theorem liftThird_oldRead (root : Fin m)
    (a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)) :
    oldRead F root (liftThirdAssignment F root a) = ComponentCopy.oldRead (F.componentMinVariables root) a := rfl

theorem liftThird_read (root : Fin m) (side : Fin 2)
    (a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)) :
    read F root side (liftThirdAssignment F root a) = ComponentCopy.copyRead (F.componentMinVariables root) a := by
  funext x
  by_cases hx : x ∈ F.componentMinVariables root
  · exact (read_selected F root side _ ⟨x, hx⟩).trans
      (ComponentCopy.copyRead_selected (F.componentMinVariables root) a ⟨x, hx⟩).symm
  · exact (read_other F root side _ hx).trans
      (ComponentCopy.copyRead_other (F.componentMinVariables root) a hx).symm

theorem liftThird_auxiliary (root : Fin m)
    (a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y))
    (j : Fin (F.outsideRecords root).length) :
    liftThirdAssignment F root a (.inr (.inr j)) =
      ComponentCopy.copyRead (F.componentMinVariables root) a ((F.outsideRecords root).get j).1.val :=
  (ComponentCopy.copyRead_selected (F.componentMinVariables root) a ((F.outsideRecords root).get j).1).symm

theorem liftThird_solution (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    {a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)}
    (ha : a ∈ (F.thirdCoverSystem root hk hcycle).Solutions) :
    liftThirdAssignment F root a ∈ (system F root hk hcycle (finalTables F root)).Solutions := by
  have hrows := (ComponentCopy.system_solutions_iff P (F.componentMinVariables root) (F.componentList root)
    F.constraintCover (F.componentLinks root hk hcycle) a).mp ha
  apply solution_of_families
  · intro j
    rw [original_satisfies_iff, liftThird_oldRead, liftThird_read]
    exact hrows.1 j
  · intro j
    rw [copied_satisfies_iff, liftThird_read]
    exact hrows.2.1 j
  · intro side j
    rw [coupling_satisfies_iff, liftThird_read, liftThird_auxiliary]
  · intro j
    rw [cover_satisfies_iff, liftThird_oldRead, liftThird_read]
    obtain ⟨p, hp, heq⟩ := F.outsideRecords_sound root (List.get_mem (F.outsideRecords root) j)
    have hpair := F.thirdCover_solution_cover_pair root hk hcycle ha ((F.outsideRecords root).get j).1 p hp
    have hcoverEq := chosenStableCover_eq_of_congruence_eq heq (F.irreducibleAt p)
      (F.outsideRecords_irreducible root j)
    rw [hcoverEq] at hpair
    simpa only [ComponentCopy.oldRead, ComponentCopy.copyRead_selected] using hpair
  · intro entry he
    rw [optimal_satisfies_iff, liftThird_oldRead, liftThird_read]
    have hpair := ComponentCopy.entry_mem_of_solution P (F.componentMinVariables root) (F.componentList root)
      F.constraintCover (F.componentLinks root hk hcycle) ha entry (List.mem_append.mpr (Or.inr he))
    simpa only [ComponentCopy.oldRead, ComponentCopy.copyRead_selected] using hpair

theorem liftThird_restricted_solution (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (domains : ∀ x, Set (A x)) {a : ∀ y, A (ComponentCopy.parent (F.componentMinVariables root) y)}
    (ha : a ∈ (F.thirdCoverSystem root hk hcycle).restrictedSolutions
      (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y))) :
    liftThirdAssignment F root a ∈ (system F root hk hcycle (finalTables F root)).restrictedSolutions
      (fun z => domains (parent F root z)) := by
  refine ⟨liftThird_solution F root hk hcycle ha.1, ?_⟩
  intro z
  cases z with
  | inl x => exact ha.2 (.inl x)
  | inr z =>
    cases z with
    | inl sx => exact ha.2 (.inr sx.2)
    | inr j => exact ha.2 (.inr ((F.outsideRecords root).get j).1)

theorem third_unsatisfiable_of_final_unsatisfiable (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (domains : ∀ x, Set (A x))
    (hfinal : (system F root hk hcycle (finalTables F root)).restrictedSolutions
      (fun z => domains (parent F root z)) = ∅) :
    (F.thirdCoverSystem root hk hcycle).restrictedSolutions
      (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := liftThird_restricted_solution F root hk hcycle domains ha
  rw [hfinal] at h
  exact h

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
