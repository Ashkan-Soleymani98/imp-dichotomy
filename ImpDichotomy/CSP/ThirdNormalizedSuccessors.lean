import ImpDichotomy.CSP.ThirdCoverProgress
import ImpDichotomy.CSP.CrucialCoverStates

/-!
# Actual normalized T3 successors and the closed binary branch

An actual unsatisfiable T3 system is normalized by the proved finite T1
construction on exactly its copied variable type. Its parent onto the
old variables is the literal projection, and source 9.14 supplies all
five progress properties as soon as the smaller criticality induction
provides the resulting fork data. In the source-9.13 first/binary branch,
the required T3 unsatisfiability is already proved and is discharged here.
The general second-branch unsatisfiability remains separate.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
  (D : ∀ x,Set (A x))

structure NormalizedThirdSuccessor where
  count : ℕ
  normalized : NormalizedSystem (ComponentCopy.Variable (F.componentMinVariables root))
    (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y)) count
  identity_cover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id normalized.system
  crucial : normalized.system.IsCrucial
    (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
    (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y))
  compatible : normalized.system.PreservedBy
    (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))

noncomputable def NormalizedThirdSuccessor.toCover
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) : NormalizedExpandedCover P w where
  Variables := ComponentCopy.Variable (F.componentMinVariables root)
  finite := inferInstance
  decidableEq := inferInstance
  parent := ComponentCopy.parent (F.componentMinVariables root)
  count := N.count
  normalized := N.normalized
  covering := (F.thirdCoverSystem_expanded root hk hcycle hinj).trans N.identity_cover
  compatible := N.compatible

theorem NormalizedThirdSuccessor.parent_surjective
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    Function.Surjective (NormalizedThirdSuccessor.toCover F root hk hcycle D N hinj).parent :=
  fun x => ⟨.inl x,rfl⟩

noncomputable def NormalizedThirdSuccessor.toState
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) : CrucialCoverState P w D where
  cover := NormalizedThirdSuccessor.toCover F root hk hcycle D N hinj
  parent_surjective := NormalizedThirdSuccessor.parent_surjective F root hk hcycle D N hinj
  crucial := N.crucial

theorem exists_normalizedThirdSuccessor (hne : ∀ x,(D x).Nonempty)
    (hzero : (F.thirdCoverSystem root hk hcycle).restrictedSolutions
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y))=∅) :
    Nonempty (F.NormalizedThirdSuccessor root hk hcycle D) := by
  obtain ⟨n,Q,hcover,hQ,hcompat⟩ := (F.thirdCoverSystem root hk hcycle).exists_crucial_expanded
    (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
    (F.thirdCoverSystem_compatible root hk hcycle)
    (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y))
    (fun y => hne _) hzero
  exact ⟨⟨n,Q,hcover,hQ,hcompat⟩⟩

theorem exists_binary_normalizedThirdSuccessor
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
          (((F.componentSystem root).constraint j).scope i)=
            coordinateFork ((F.componentSystem root).constraint j).relation i)
    (hadj : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        ∀ c∈F.firstCharacteristic (((F.componentSystem root).constraint j).scope i),
          ∀ d∈F.firstCharacteristic (((F.componentSystem root).constraint j).scope i),AreAdjacent c d)
    (hne : ∀ x,(D x).Nonempty) (hone : P.IsOneConsistentOn D)
    (hP : P.IsCrucial w D) (hminne : (F.componentMinVariables root).Nonempty) :
    Nonempty (F.NormalizedThirdSuccessor root hk hcycle D) :=
  F.exists_normalizedThirdSuccessor root hk hcycle D hne
    (F.thirdCover_binary_unsatisfiable root hk hcycle hinj hlinked hadj hone hP hminne)

theorem NormalizedThirdSuccessor.progress
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (G : ForkData N.normalized.system (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D)
    (hcomponent : ((F.componentSystem root).restrictedSolutions D).Nonempty)
    (hadj : ∀ x : F.componentMinVariables root,
      ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    (∀ x : F.componentMinVariables root,
      StrictStep optimalUpward (G.characteristic (.inr x)) (F.characteristic x.val)) ∧
    (∀ x,Step optimalUpward (G.characteristic (.inl x)) (F.characteristic x)) ∧
    (∀ x : F.componentMinVariables root,¬F.IsStable x.val →
      StrictStep optimalUpward (G.characteristic (.inl x.val)) (F.characteristic x.val)) ∧
    (∀ y,F.IsStable y → ∀ x : F.componentMinVariables root,
      ¬(N.normalized.system.Friends (.inl y) (.inr x) ∧ N.normalized.system.Friends (.inl y) (.inl x.val))) ∧
    (∃ x,P.Occurs x ∧ N.normalized.system.Occurs (.inl x)) :=
  F.third_cover_progress root hk hcycle G hinjP D hP hcomponent N.identity_cover N.crucial
    N.compatible N.normalized.scope_injective hadj

end ImpDichotomy.CSP.Heterogeneous.ForkData
