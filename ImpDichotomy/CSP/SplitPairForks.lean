import ImpDichotomy.CSP.WeakConstraintForks
import ImpDichotomy.CSP.StableCoverSymmetry

/-!
# Actual new congruences above T2's added binary tables

A reflexive symmetric pair table lies in either of its actual coordinate
forks.  Concrete global-tuple realization and predicate weakening carry
these pairs into every new actual coordinate congruence.  In particular a
stable-cover table forces a strict extension of its source congruence.
No rectangularity or equivalence of the old added binary table is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.SplitVariable

open Algebra Relations

variable {X : Type} {A : X → Type} [DecidableEq X] [∀ y, Nonempty (A y)]

theorem pairConstraint_subset_semanticFork (x : X) (R : Set (A x × A x))
    (hrefl : ∀ a, (a, a) ∈ R) (hsymm : ∀ a b, (a, b) ∈ R → (b, a) ∈ R) (side : Fin 2) :
    R ⊆ (pairConstraint x R).semanticFork (.inl side) := by
  letI : DecidableEq (pairConstraint x R).Index := inferInstanceAs (DecidableEq (Fin 2))
  change R ⊆ (pairConstraint x R).semanticFork ((pairConstraint x R).scope side)
  rw [← (pairConstraint x R).coordinateFork_eq_semanticFork Sum.inl_injective side]
  rintro ⟨a, b⟩ hab
  fin_cases side
  · refine ⟨![a, b], hab, rfl, ?_⟩
    have heq : Function.update (![a, b] : Fin 2 → A x) 0 b = fun _ => b := by
      funext i
      fin_cases i <;> simp
    change Function.update (![a, b] : Fin 2 → A x) (0 : Fin 2) b ∈ (pairConstraint x R).relation
    rw [heq]
    exact hrefl b
  · refine ⟨![b, a], hsymm a b hab, rfl, ?_⟩
    have heq : Function.update (![b, a] : Fin 2 → A x) 1 b = fun _ => b := by
      funext i
      fin_cases i <;> simp
    change Function.update (![b, a] : Fin 2 → A x) (1 : Fin 2) b ∈ (pairConstraint x R).relation
    rw [heq]
    exact hrefl b

end ImpDichotomy.CSP.Heterogeneous.SplitVariable

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {n k : ℕ} [DecidableEq X] [∀ y, Nonempty (A y)]
    {w : ∀ x, (Fin k → A x) → A x} {x : X}
    {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
    [∀ j, DecidableEq (Q.constraint j).Index]
    (G : ForkData Q (fun y => w (SplitVariable.parent x y)))

theorem split_pair_subset_congruence (side : Fin 2) (q : OccurrenceAt Q (.inl side))
    (hinj : Function.Injective (Q.constraint q.val.constraint).scope)
    (R : Set (A x × A x)) (hrefl : ∀ a, (a, a) ∈ R)
    (hsymm : ∀ a b, (a, b) ∈ R → (b, a) ∈ R)
    (hweak : (Q.constraint q.val.constraint).WeakerOrEquivalent (SplitVariable.pairConstraint x R)) :
    R ⊆ congruencePairs (G.congruenceAt q) := by
  rintro ⟨a, b⟩ hab
  apply (G.congruenceAt_iff_semanticFork q hinj a b).mpr
  exact Constraint.semanticFork_mono hweak.2 (.inl side)
    (SplitVariable.pairConstraint_subset_semanticFork x R hrefl hsymm side hab)

theorem split_stableCover_strict_congruence [Finite (A x)]
    (side : Fin 2) (q : OccurrenceAt Q (.inl side))
    (hinj : Function.Injective (Q.constraint q.val.constraint).scope)
    {c : OperationCongruence (w x)} (hc : IsIrreducibleCongruence c)
    (hweak : (Q.constraint q.val.constraint).WeakerOrEquivalent
      (SplitVariable.pairConstraint x (chosenStableCover hc))) :
    congruencePairs c ⊂ congruencePairs (G.congruenceAt q) :=
  (chosenStableCover_strict hc).trans_le
    (G.split_pair_subset_congruence side q hinj (chosenStableCover hc)
      (chosenStableCover_reflexive hc) (fun _ _ h => chosenStableCover_symm hc h) hweak)

end ImpDichotomy.CSP.Heterogeneous.ForkData
