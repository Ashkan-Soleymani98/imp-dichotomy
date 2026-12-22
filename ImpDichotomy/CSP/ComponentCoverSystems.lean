import ImpDichotomy.CSP.ComponentCopySystems
import ImpDichotomy.CSP.CanonicalConstraintCovers

/-!
# Component copies with the actual least critical-table covers

The covered tables in the literal finite construction are instantiated by
the previously proved least compatible covers.  They are not a supplied
collection of arbitrary extensions or a correctness premise about T3.
The old/new links remain explicit data here; the later T3 algebra chooses
its particular congruence covers and optimal congruences.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def componentCopySystem (selected : Finset X) (component : List (Fin m))
    (links : List (ComponentCopy.Link (A := A) selected)) :
    System (ComponentCopy.Variable selected) (fun y => A (ComponentCopy.parent selected y))
      (m + component.length + links.length) :=
  ComponentCopy.system P selected component F.constraintCover links

theorem componentCopySystem_expandedCovering (selected : Finset X) (component : List (Fin m))
    (links : List (ComponentCopy.Link (A := A) selected))
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (href : ∀ j : Fin links.length, ∀ a : A (links.get j).1.val, (a, a) ∈ (links.get j).2) :
    ExpandedCovering P (ComponentCopy.parent selected) (F.componentCopySystem selected component links) :=
  ComponentCopy.expandedCovering P selected component F.constraintCover links hinj
    (fun j _ => (F.constraintCover_strict j).le) href

theorem componentCopySystem_compatible (selected : Finset X) (component : List (Fin m))
    (links : List (ComponentCopy.Link (A := A) selected))
    (hlinks : ∀ j : Fin links.length, CompatibleRelation
      (w (links.get j).1.val) (w (links.get j).1.val) (links.get j).2) :
    ∀ j, ((F.componentCopySystem selected component links).constraint j).Compatible
      (fun y => w (ComponentCopy.parent selected y)) :=
  ComponentCopy.system_compatible P selected component F.constraintCover links w
    (fun j => (F.critical j).meet_irreducible.closed)
    (fun j _ => F.constraintCover_closed j) hlinks

theorem componentCopySystem_solution_pullback (selected : Finset X) (component : List (Fin m))
    (links : List (ComponentCopy.Link (A := A) selected))
    (href : ∀ j : Fin links.length, ∀ a : A (links.get j).1.val, (a, a) ∈ (links.get j).2)
    {a : ∀ x, A x} (ha : a ∈ P.Solutions) :
    (fun y => a (ComponentCopy.parent selected y)) ∈
      (F.componentCopySystem selected component links).Solutions :=
  ComponentCopy.solution_pullback P selected component F.constraintCover links
    (fun j _ => (F.constraintCover_strict j).le) href ha

end ImpDichotomy.CSP.Heterogeneous.ForkData
