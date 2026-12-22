import ImpDichotomy.CSP.CrucialCoverStates
import ImpDichotomy.CSP.CharacteristicStrengthMonotonicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# One explicit finite score bound for every actual expanded-cover state

All copied carrier operations are the original operations at their
literal parents. Summing the finite characteristic-cardinality bounds
over the original variable type therefore bounds the positive strength
of every variable in every numbered cover. No bound on the number of
copies or constraints is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations CharacteristicOrder
open scoped BigOperators

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [∀ x,Finite (A x)]
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x}

noncomputable def characteristicStrengthBound (w : ∀ x,(Fin k → A x) → A x) : ℕ :=
  ∑ x, (Nat.card (Characteristic (OperationCongruence (w x)))+1)

theorem original_characteristic_card_le_bound (x : X) :
    Nat.card (Characteristic (OperationCongruence (w x)))+1≤characteristicStrengthBound w := by
  unfold characteristicStrengthBound
  exact Finset.single_le_sum
    (f := fun y : X => Nat.card (Characteristic (OperationCongruence (w y)))+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

theorem NormalizedExpandedCover.numbered_characteristic_strength_bound
    (C : NormalizedExpandedCover P w)
    (G : ForkData C.numberedSystem (fun y => w (C.numberedParent y)))
    (y : Fin (Fintype.card C.Variables)) :
    0<strength optimalUpward (G.characteristic y) ∧
      strength optimalUpward (G.characteristic y)≤characteristicStrengthBound w :=
  ⟨strength_pos _ _,(strength_le _ _).trans (original_characteristic_card_le_bound (C.numberedParent y))⟩

end ImpDichotomy.CSP.Heterogeneous
