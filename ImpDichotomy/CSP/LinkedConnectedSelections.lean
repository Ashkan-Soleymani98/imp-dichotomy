import ImpDichotomy.CSP.LinkedComponentNonlinearContradiction
import ImpDichotomy.CSP.LinkedComponentPCContradiction

/-! # Literal linked connected selections for the source 9.6/9.7 handoff

These are actual finite lists of original constraint indices with the
checked algebraic fork data and actual linkedness/connectedness proofs.
The stronger source-9.6 output also retains failure of subdirectness.
No existence theorem or transformation principle is built into these
data. Maximal component bookkeeping, when needed by the source-9.6
construction, is separate from the selection used by the 9.7 argument.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} {A : X → Type} {m r : ℕ}
  (P : System X A m) [∀ j,DecidableEq (P.constraint j).Index]
  (w : ∀ x,(Fin r → A x) → A x)

structure LinkedConnectedSelection where
  count : ℕ
  positive : 0 < count
  indices : Fin count → Fin m
  forks : ForkData (P.selectConstraints indices) w
  connected : forks.IsConnected
  linked : (P.selectConstraints indices).IsLinked

structure NonSubdirectLinkedConnectedSelection extends LinkedConnectedSelection P w where
  not_subdirect : ¬Relations.IsSubdirectRelation (P.selectConstraints indices).Solutions

variable {P w}

def LinkedConnectedSelection.of_connected (F : ForkData P w) (hm : 0 < m)
    (hconnected : F.IsConnected) (hlinked : P.IsLinked) : LinkedConnectedSelection P w := {
  count := m
  positive := hm
  indices := id
  forks := F
  connected := hconnected
  linked := hlinked
}

theorem System.IsCrucial.false_of_linkedConnectedSelection_absorbing_or_central
    [Fintype X] [∀ x,Fintype (A x)]
    {D : ∀ x,Set (A x)} (hcr : P.IsCrucial w D) (hD : ∀ x,(D x).Nonempty)
    (hP : P.PreservedBy w) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : ∀ x,IsSpecialWeakNearUnanimity (w x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (L : LinkedConnectedSelection P w)
    (hsat : P.Solutions.Nonempty)
    {kind : ReductionKind} (hkind : kind=.absorbing ∨ kind=.central)
    (hfamily : UniformStructuralFamily kind w D) : False :=
  hcr.false_of_linked_component_absorbing_or_central hD hP hinj hw hr hcycle
    L.indices L.positive L.forks L.connected L.linked hsat hkind hfamily

end ImpDichotomy.CSP.Heterogeneous
