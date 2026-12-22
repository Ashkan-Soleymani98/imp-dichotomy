import ImpDichotomy.CSP.ThirdUnchangedSources
import ImpDichotomy.CSP.CharacteristicRetention

/-!
# Exact T3 characteristic equality outside MinVar, source 9.14

All original congruences are retained at an unchanged name. The actual
new table classification adds only strict upper extensions of old
congruences nonadjacent to every old minimum. Thus both actual minimal
families, and hence the complete characteristic, are unchanged.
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

theorem third_other_characteristic_eq
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : X) (hx : x∉F.componentMinVariables root) :
    G.characteristic (.inl x)=F.characteristic x := by
  have hretain := F.third_other_coordinateCongruences_retained root hk hcycle G hinjP D hP
    hcover hQ hcompatible hinjQ x hx
  have hsource := F.third_other_congruence_sources root hk hcycle G hinjP D hP
    hcover hQ hcompatible hinjQ x hx
  have hfirst : G.firstCharacteristic (.inl x)=F.firstCharacteristic x :=
    minimalMembers_eq_of_retained_refinement hretain (by
      intro a ha
      rcases hsource a ha with ha | ⟨b,hb,hba,_⟩
      · exact ⟨a,ha,le_rfl⟩
      · exact ⟨b,hb,hba.le⟩)
  have hsecond : G.secondCharacteristic (.inl x)=F.secondCharacteristic x :=
    second_minimalMembers_eq_of_retained_upper_additions AreAdjacent hretain hsource
  exact Prod.ext hfirst hsecond

end ImpDichotomy.CSP.Heterogeneous.ForkData
