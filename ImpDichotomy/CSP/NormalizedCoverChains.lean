import ImpDichotomy.CSP.NumberedExpandedCovers
import ImpDichotomy.CSP.NumberedCrucialReductions
import ImpDichotomy.CSP.LinkedConnectedSelections

/-!
# Literal normalized cover composition through the current numbering

The source-9.6 process constructs the next finite system over copies of
the current numbered variables. Composing its actual parent map with
the current parent gives one normalized expanded cover of the original
system. The physical next system and all of its constraint tables are
unchanged. Onto parent maps remain onto, so proper minimal reductions
and their copied distinct-domain profiles are retained along the trace.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NormalizedExpandedCover

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x}

noncomputable def afterNumbered (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.numberedSystem (fun y => w (C.numberedParent y))) :
    NormalizedExpandedCover P w where
  Variables := E.Variables
  finite := E.finite
  decidableEq := E.decidableEq
  parent := fun y => C.numberedParent (E.parent y)
  count := E.count
  normalized := E.normalized
  covering := C.numbered_cover.trans E.covering
  compatible := E.compatible

theorem afterNumbered_system (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.numberedSystem (fun y => w (C.numberedParent y))) :
    (C.afterNumbered E).system=E.system := rfl

theorem afterNumbered_numberedSystem (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.numberedSystem (fun y => w (C.numberedParent y))) :
    (C.afterNumbered E).numberedSystem=E.numberedSystem := rfl

theorem afterNumbered_parent_surjective (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.numberedSystem (fun y => w (C.numberedParent y)))
    (hC : Function.Surjective C.parent) (hE : Function.Surjective E.parent) :
    Function.Surjective (C.afterNumbered E).parent :=
  (C.numberedParent_surjective hC).comp hE

theorem afterNumbered_crucial (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.numberedSystem (fun y => w (C.numberedParent y)))
    (B : ∀ x,Set (A x))
    (hE : E.system.IsCrucial (fun y => w (C.numberedParent (E.parent y)))
      (fun y => B (C.numberedParent (E.parent y)))) :
    (C.afterNumbered E).system.IsCrucial (fun y => w ((C.afterNumbered E).parent y))
      (fun y => B ((C.afterNumbered E).parent y)) := hE

def afterNumbered_terminal_selection (C : NormalizedExpandedCover P w)
    (E : NormalizedExpandedCover C.numberedSystem (fun y => w (C.numberedParent y)))
    (selection : NonSubdirectLinkedConnectedSelection E.system
      (fun y => w (C.numberedParent (E.parent y)))) :
    NonSubdirectLinkedConnectedSelection (C.afterNumbered E).system
      (fun y => w ((C.afterNumbered E).parent y)) := selection

end ImpDichotomy.CSP.Heterogeneous.NormalizedExpandedCover
