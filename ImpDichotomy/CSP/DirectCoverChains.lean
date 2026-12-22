import ImpDichotomy.CSP.CrucialCoverStates

/-!
# Direct composition retains the literal split/copy variable type

Normalized covers can be composed on their actual finite variable types.
No intermediate canonical renumbering is needed, so persistent names and
literal T2/T3 parent maps remain definitionally the maps used by the
physical-name population trace.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x}

noncomputable def NormalizedExpandedCover.afterDirect (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.system (fun y => w (C.parent y))) : NormalizedExpandedCover P w where
  Variables := E.Variables
  finite := E.finite
  decidableEq := E.decidableEq
  parent := fun y => C.parent (E.parent y)
  count := E.count
  normalized := E.normalized
  covering := C.covering.trans E.covering
  compatible := E.compatible

@[simp] theorem NormalizedExpandedCover.afterDirect_system (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.system (fun y => w (C.parent y))) :
    (C.afterDirect E).system=E.system := rfl

@[simp] theorem NormalizedExpandedCover.afterDirect_parent (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.system (fun y => w (C.parent y))) (y : E.Variables) :
    (C.afterDirect E).parent y=C.parent (E.parent y) := rfl

theorem NormalizedExpandedCover.afterDirect_parent_surjective (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.system (fun y => w (C.parent y)))
    (hC : Function.Surjective C.parent) (hE : Function.Surjective E.parent) :
    Function.Surjective (C.afterDirect E).parent := hC.comp hE

noncomputable def CrucialCoverState.afterDirect {D : ∀ x,Set (A x)} (S : CrucialCoverState P w D)
    (E : NormalizedExpandedCover S.cover.system (fun y => w (S.cover.parent y)))
    (honto : Function.Surjective E.parent)
    (hcr : E.system.IsCrucial (fun y => w (S.cover.parent (E.parent y)))
      (fun y => D (S.cover.parent (E.parent y)))) : CrucialCoverState P w D where
  cover := S.cover.afterDirect E
  parent_surjective := S.cover.afterDirect_parent_surjective E S.parent_surjective honto
  crucial := hcr

def CrucialCoverState.afterDirect_terminal_selection {D : ∀ x,Set (A x)}
    (S : CrucialCoverState P w D)
    (E : NormalizedExpandedCover S.cover.system (fun y => w (S.cover.parent y)))
    (honto : Function.Surjective E.parent)
    (hcr : E.system.IsCrucial (fun y => w (S.cover.parent (E.parent y)))
      (fun y => D (S.cover.parent (E.parent y))))
    (selection : NonSubdirectLinkedConnectedSelection E.system
      (fun y => w (S.cover.parent (E.parent y)))) :
    NonSubdirectLinkedConnectedSelection (S.afterDirect E honto hcr).cover.system
      (fun y => w ((S.afterDirect E honto hcr).cover.parent y)) := selection

end ImpDichotomy.CSP.Heterogeneous
