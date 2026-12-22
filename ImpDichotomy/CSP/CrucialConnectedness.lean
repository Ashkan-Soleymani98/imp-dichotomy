import ImpDichotomy.CSP.ParentBridgeTransport
import ImpDichotomy.CSP.CrucialIncidence

/-!
# Connected unsatisfiable expanded coverings force original connectedness

Actual cruciality supplies copied constraints and proves ordinary
incidence connectedness.  Expanded-cover path skeletons supply cycle
consistency after parent identification.  Actual global bridges in that
identified connected system prove adjacency at every shared original
variable.  Thus the original bridge-adjacency graph is connected, with
no copied-occurrence, path-lifting, or nonfragmentation premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {m l k : ℕ} [DecidableEq X]
    [∀ x, Finite (A x)] [∀ x, Nonempty (A x)]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

namespace ForkData

/-- The substantive source 8.25 connectedness assertion in the
cycle-consistent normalized setting used by the CSP algorithm. -/
theorem connected_of_unsatisfiable_expanded_cover
    {D : ∀ x, Set (A x)} (hcr : P.IsCrucial w D)
    (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    [∀ j : Fin l, DecidableEq (Q.constraint j).Index]
    (G : ForkData Q (fun y => w (parent y)))
    (hcover : ExpandedCovering P parent Q)
    (hunsat : Q.restrictedSolutions (fun y => D (parent y)) = ∅)
    (hconnected : G.IsConnected) : F.IsConnected := by
  have hGcycle := hcover.pushForward_cycle hinj hcycle
  have hGconnected := G.connected_pushForward hconnected
  have hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (parent y)) :=
    fun j => (G.critical j).meet_irreducible.closed
  have hadj : ∀ {j r : Fin m}, P.SharesVariable j r → F.ConstraintAdjacent j r := by
    rintro j r ⟨i, i', hvar⟩
    obtain ⟨u, hinju, hweaku, hequ⟩ :=
      (hcr.constraint j).exists_equivalent_parent_constraint hcover hcompatible hunsat
    obtain ⟨v, hinjv, hweakv, heqv⟩ :=
      (hcr.constraint r).exists_equivalent_parent_constraint hcover hcompatible hunsat
    have hscopeu := (P.constraint j).scopeVariables_eq_of_weaker_equivalent_noDummy
      ((Q.constraint u).pushForward parent) (hinj j) (hcr.constraint j).no_dummy hweaku hequ
    have hscopev := (P.constraint r).scopeVariables_eq_of_weaker_equivalent_noDummy
      ((Q.constraint v).pushForward parent) (hinj r) (hcr.constraint r).no_dummy hweakv heqv
    have hi : (P.constraint j).scope i ∈ (P.constraint j).scopeVariables := ⟨i, rfl⟩
    have hi' : (P.constraint r).scope i' ∈ (P.constraint r).scopeVariables := ⟨i', rfl⟩
    obtain ⟨iu, hiu⟩ := (Eq.to_iff (congrArg
      (fun S : Set X => (P.constraint j).scope i ∈ S) hscopeu)).mp hi
    obtain ⟨iv, hiv⟩ := (Eq.to_iff (congrArg
      (fun S : Set X => (P.constraint r).scope i' ∈ S) hscopev)).mp hi'
    let p : OccurrenceAt P ((P.constraint j).scope i) := OccurrenceAt.argument P j i
    let q : OccurrenceAt P ((P.constraint j).scope i) := ⟨⟨r, i'⟩, hvar.symm⟩
    let pu : OccurrenceAt (Q.pushForward parent) ((P.constraint j).scope i) := ⟨⟨u, iu⟩, hiu⟩
    let qv : OccurrenceAt (Q.pushForward parent) ((P.constraint j).scope i) :=
      ⟨⟨v, iv⟩, hiv.trans hvar.symm⟩
    have hcp : F.congruenceAt p = G.pushForward.congruenceAt pu :=
      F.congruenceAt_eq_of_predicate_eq G.pushForward p pu (hinj j) hinju hequ.symm
    have hcq : F.congruenceAt q = G.pushForward.congruenceAt qv :=
      F.congruenceAt_eq_of_predicate_eq G.pushForward q qv (hinj r) hinjv heqv.symm
    obtain ⟨B, hB, href⟩ := G.pushForward.common_variable_bridge hGcycle hGconnected pu qv
    rw [← hcp, ← hcq] at hB
    exact ⟨i, i', F.adjacent_of_common_bridge p q hB href⟩
  intro j r
  induction hcr.incidence_connected j r with
  | refl => exact .refl
  | tail hpath hedge ih => exact ih.tail (hadj hedge)

end ForkData
end ImpDichotomy.CSP.Heterogeneous
