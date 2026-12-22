import ImpDichotomy.CSP.ThirdCommonVariable

/-!
# All five actual T1(T3) progress properties, source 9.14

The literal original/copy/cover/link construction and the actual T1
crucial cover imply the three exact characteristic comparisons, the
stable-variable friendship exclusion, and an actual common occurring
variable. The component's reduced solution discharges the nonempty
physical-variable edge case. The separate source-9.13 unsatisfiability
proof is still needed to construct the crucial T1 cover used here.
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

theorem third_cover_progress
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcomponent : ((F.componentSystem root).restrictedSolutions D).Nonempty)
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
      StrictStep optimalUpward (G.characteristic (.inl x.val)) (F.characteristic x.val)) ∧
    (∀ y,F.IsStable y → ∀ x : F.componentMinVariables root,
      ¬(Q.Friends (.inl y) (.inr x) ∧ Q.Friends (.inl y) (.inl x.val))) ∧
    (∃ x,P.Occurs x ∧ Q.Occurs (.inl x)) := by
  have hcompare := F.third_characteristic_comparisons root hk hcycle G hinjP D hP hcover hQ
    hcompatible hinjQ hadj
  exact ⟨hcompare.1,hcompare.2.1,hcompare.2.2,
    fun y hy x => F.third_stable_not_friend_child_and_parent root hk hcycle hcover y hy x,
    F.third_has_common_occurring_variable root hk hcycle G hinjP D hP hcomponent hcover hQ hcompatible hinjQ⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
