import ImpDichotomy.CSP.NativeVariableEquivalences
import ImpDichotomy.CSP.SimultaneousCrucialCovers

/-! # Actual finite renumbering of normalized expanded covers -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ}
    {P : System X A m} {w : ∀ x, (Fin r → A x) → A x}

noncomputable def NormalizedExpandedCover.variableNumbering (C : NormalizedExpandedCover P w) :
    C.Variables ≃ Fin (Fintype.card C.Variables) := Fintype.equivFin _

noncomputable def NormalizedExpandedCover.numberedParent (C : NormalizedExpandedCover P w) :
    Fin (Fintype.card C.Variables) → X := fun i => C.parent (C.variableNumbering.symm i)

noncomputable def NormalizedExpandedCover.numberedSystem (C : NormalizedExpandedCover P w) :
    System (Fin (Fintype.card C.Variables)) (fun i => A (C.numberedParent i)) C.count :=
  C.system.renameVariables C.variableNumbering

theorem NormalizedExpandedCover.numbered_cover (C : NormalizedExpandedCover P w) :
    ExpandedCovering P C.numberedParent C.numberedSystem :=
  C.covering.trans (C.system.renameVariables_cover C.variableNumbering C.normalized.scope_injective)

theorem NormalizedExpandedCover.numberedParent_surjective (C : NormalizedExpandedCover P w)
    (honto : Function.Surjective C.parent) : Function.Surjective C.numberedParent :=
  honto.comp C.variableNumbering.symm.surjective

theorem NormalizedExpandedCover.numbered_solutions_nonempty_iff (C : NormalizedExpandedCover P w) :
    C.numberedSystem.Solutions.Nonempty ↔ C.system.Solutions.Nonempty :=
  C.system.renameVariables_solutions_nonempty_iff C.variableNumbering

theorem NormalizedExpandedCover.numbered_preserved (C : NormalizedExpandedCover P w) :
    C.numberedSystem.PreservedBy (fun i => w (C.numberedParent i)) :=
  C.system.renameVariables_preserved C.variableNumbering (w := fun y => w (C.parent y))
    (fun j => C.compatible j)

end ImpDichotomy.CSP.Heterogeneous
