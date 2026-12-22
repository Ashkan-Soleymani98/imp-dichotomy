import ImpDichotomy.CSP.HeterogeneousRenaming
import ImpDichotomy.CSP.ExpandedDomainConsistency

/-!
# Actual finite native variable renumbering

An equivalence renames every literal argument scope and transports its
actual typed table. Both solution directions are proved, including empty
carriers. For normalized original scopes the actual source expanded-cover
construction proves cycle consistency and current-domain one-consistency.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {m r : ℕ}

def System.renameVariables (P : System X A m) (e : X ≃ Y) :
    System Y (fun y => A (e.symm y)) m :=
  ⟨fun j => (P.constraint j).renameVariables e.symm e e.symm_apply_apply⟩

theorem System.renameVariables_pullback_solution_iff (P : System X A m) (e : X ≃ Y)
    (a : ∀ x, A x) :
    (fun y => a (e.symm y)) ∈ (P.renameVariables e).Solutions ↔ a ∈ P.Solutions := by
  constructor
  · intro ha j
    exact ((P.constraint j).renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply a).mp (ha j)
  · intro ha j
    exact ((P.constraint j).renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply a).mpr (ha j)

theorem System.renameVariables_solutions_nonempty_iff (P : System X A m) (e : X ≃ Y) :
    (P.renameVariables e).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Constraint.renameAssignment e.symm e e.symm_apply_apply a, ?_⟩
    intro j
    exact ((P.constraint j).renamed_satisfies_iff e.symm e e.symm_apply_apply a).mp (ha j)
  · rintro ⟨a, ha⟩
    exact ⟨fun y => a (e.symm y), (P.renameVariables_pullback_solution_iff e a).mpr ha⟩

theorem System.renameVariables_preserved (P : System X A m) (e : X ≃ Y)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) :
    (P.renameVariables e).PreservedBy (fun y => w (e.symm y)) :=
  fun j => (P.constraint j).renamed_compatible e.symm e e.symm_apply_apply w (hP j)

theorem System.renameVariables_cover (P : System X A m) (e : X ≃ Y)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P e.symm (P.renameVariables e) := by
  constructor
  intro j
  refine Or.inl ⟨?_, j, (P.constraint j).renamed_parent_weakerEquivalent e.symm e e.symm_apply_apply⟩
  change Function.Injective
    (((P.constraint j).renameVariables e.symm e e.symm_apply_apply).pushForward e.symm).scope
  rw [(P.constraint j).renamed_parent_scope_eq e.symm e e.symm_apply_apply]
  exact hinj j

theorem System.renameVariables_scope_injective (P : System X A m) (e : X ≃ Y)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ∀ j, Function.Injective ((P.renameVariables e).constraint j).scope :=
  fun j => e.injective.comp (hinj j)

theorem System.renameVariables_pathCycle [∀ x, Nonempty (A x)] (P : System X A m) (e : X ≃ Y)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) (hcycle : P.IsPathCycleConsistent) :
    (P.renameVariables e).IsPathCycleConsistent := (P.renameVariables_cover e hinj).path_cycle hinj hcycle

theorem System.renameVariables_oneConsistentOn (P : System X A m) (e : X ≃ Y)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty) (hone : P.IsOneConsistentOn D) :
    (P.renameVariables e).IsOneConsistentOn (fun y => D (e.symm y)) :=
  (P.renameVariables_cover e hinj).oneConsistentOn hinj D hD hone

end ImpDichotomy.CSP.Heterogeneous
