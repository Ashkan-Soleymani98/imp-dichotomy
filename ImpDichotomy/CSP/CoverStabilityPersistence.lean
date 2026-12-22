import ImpDichotomy.CSP.SplitNormalizedSuccessors
import ImpDichotomy.CSP.ThirdNormalizedSuccessors
import ImpDichotomy.CSP.CharacteristicStability

/-!
# Stable surviving old names remain stable under both actual cover moves

The proved characteristic equalities, together with the finite
characterization of actual stability, discharge the stability-persistence
condition needed by the scheduler. The assertion concerns literal
surviving old names; the removed selected T2 name has no old occurrence.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem NormalizedSplitSuccessor.stable_old
    {x : X} (p q : OccurrenceAt P x) (D : ∀ x,Set (A x))
    (N : F.NormalizedSplitSuccessor p q D)
    (G : ForkData N.normalized.system (fun y => w (SplitVariable.parent x y)))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D)
    (y : {y : X // y≠x}) (hs : F.IsStable y.val) : G.IsStable (.inr y) := by
  have heq := F.split_other_characteristic_eq p q G hinj D hP N.identity_cover N.crucial
    N.compatible N.normalized.scope_injective y.val y.property
  have hfirst : G.firstCharacteristic (.inr y)=F.firstCharacteristic y.val := congrArg Prod.fst heq
  have hsecond : G.secondCharacteristic (.inr y)=F.secondCharacteristic y.val := congrArg Prod.snd heq
  have h := (F.isStable_iff_minima_adjacent_second_empty y.val).mp hs
  apply (G.isStable_iff_minima_adjacent_second_empty (.inr y)).mpr
  constructor
  · rw [hfirst]
    exact h.1
  · exact hsecond.trans h.2

theorem NormalizedThirdSuccessor.stable_old
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) (D : ∀ x,Set (A x))
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (G : ForkData N.normalized.system (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D)
    (y : X) (hs : F.IsStable y) : G.IsStable (.inl y) := by
  have heq : G.characteristic (.inl y)=F.characteristic y := by
    by_cases hy : y∈F.componentMinVariables root
    · exact F.third_old_characteristic_eq_of_stable root hk hcycle G hinj D hP N.identity_cover N.crucial
        N.compatible N.normalized.scope_injective ⟨y,hy⟩
        (fun c hc d hd => hs c hc.1 d hd.1) hs
    · exact F.third_other_characteristic_eq root hk hcycle G hinj D hP N.identity_cover N.crucial
        N.compatible N.normalized.scope_injective y hy
  have hfirst : G.firstCharacteristic (.inl y)=F.firstCharacteristic y := congrArg Prod.fst heq
  have hsecond : G.secondCharacteristic (.inl y)=F.secondCharacteristic y := congrArg Prod.snd heq
  have h := (F.isStable_iff_minima_adjacent_second_empty y).mp hs
  apply (G.isStable_iff_minima_adjacent_second_empty (.inl y)).mpr
  constructor
  · rw [hfirst]
    exact h.1
  · exact hsecond.trans h.2

end ImpDichotomy.CSP.Heterogeneous.ForkData
