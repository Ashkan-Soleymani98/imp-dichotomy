import ImpDichotomy.CSP.ThirdOldCharacteristicProgress
import ImpDichotomy.CSP.ThirdUnchangedCharacteristics

/-!
# The actual T1(T3) characteristic comparisons, source 9.14(1)--(3)

All three comparisons are derived for the literal copied system and its
actual T1 crucial cover. Fresh names strictly decrease, old names never
increase, and every nonstable selected old name strictly decreases. The
cruciality of T1(T3) is the separate source-9.13 obligation; no claim that
the construction is automatically crucial is hidden here.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m n k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
  {Q : System (ComponentCopy.Variable (F.componentMinVariables root))
    (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))

theorem third_characteristic_comparisons
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (hadj : ∀ x : F.componentMinVariables root,
      ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    (∀ x : F.componentMinVariables root,
      StrictStep optimalUpward (G.characteristic (.inr x)) (F.characteristic x.val)) ∧
    (∀ x,Step optimalUpward (G.characteristic (.inl x)) (F.characteristic x)) ∧
    (∀ x : F.componentMinVariables root,¬F.IsStable x.val →
      StrictStep optimalUpward (G.characteristic (.inl x.val)) (F.characteristic x.val)) := by
  refine ⟨fun x => F.third_copy_characteristic_strict root hk hcycle G hinjP D hQ hcover hinjQ x (hadj x),?_,
    fun x hx => F.third_old_characteristic_strict_of_not_stable root hk hcycle G hinjP D hP
      hcover hQ hcompatible hinjQ x (hadj x) hx⟩
  intro x
  by_cases hx : x∈F.componentMinVariables root
  · exact F.third_old_characteristic_le root hk hcycle G hinjP D hP hcover hQ hcompatible hinjQ ⟨x,hx⟩ (hadj ⟨x,hx⟩)
  · rw [F.third_other_characteristic_eq root hk hcycle G hinjP D hP hcover hQ hcompatible hinjQ x hx]
    exact Step.refl _ _

end ImpDichotomy.CSP.Heterogeneous.ForkData
