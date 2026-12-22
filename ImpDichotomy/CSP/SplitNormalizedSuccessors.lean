import ImpDichotomy.CSP.CrucialCoverStates
import ImpDichotomy.CSP.SplitPopulationWeight
import ImpDichotomy.CSP.SplitCommonVariable

/-!
# Actual normalized T2 successors with all local progress data

The literal unsatisfiable split system is normalized on exactly its
split variable type. Its actual onto parent and cruciality produce a
normalized cover state. The checked source-9.12 table proofs give strict
child characteristics, exact unchanged old characteristics, a common
occurring old variable and strict total population-weight decrease.
T2 unsatisfiability is still the precise separate source-9.11 obligation.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  {x : X} (p q : OccurrenceAt P x) (D : ∀ x,Set (A x))

structure NormalizedSplitSuccessor where
  count : ℕ
  normalized : NormalizedSystem (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) count
  identity_cover : ExpandedCovering (F.splitSystem p q) id normalized.system
  crucial : normalized.system.IsCrucial (fun y => w (SplitVariable.parent x y))
    (fun y => D (SplitVariable.parent x y))
  compatible : normalized.system.PreservedBy (fun y => w (SplitVariable.parent x y))

noncomputable def NormalizedSplitSuccessor.toCover
    (N : F.NormalizedSplitSuccessor p q D)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) : NormalizedExpandedCover P w where
  Variables := SplitVariable.Variable x
  finite := inferInstance
  decidableEq := inferInstance
  parent := SplitVariable.parent x
  count := N.count
  normalized := N.normalized
  covering := (F.splitSystem_expanded p q hinj).trans N.identity_cover
  compatible := N.compatible

theorem NormalizedSplitSuccessor.parent_surjective
    (N : F.NormalizedSplitSuccessor p q D)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    Function.Surjective (NormalizedSplitSuccessor.toCover F p q D N hinj).parent := by
  intro y
  by_cases hy : y=x
  · exact ⟨.inl 0,hy.symm⟩
  · exact ⟨.inr ⟨y,hy⟩,rfl⟩

noncomputable def NormalizedSplitSuccessor.toState
    (N : F.NormalizedSplitSuccessor p q D)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) : CrucialCoverState P w D where
  cover := NormalizedSplitSuccessor.toCover F p q D N hinj
  parent_surjective := NormalizedSplitSuccessor.parent_surjective F p q D N hinj
  crucial := N.crucial

theorem exists_normalizedSplitSuccessor (hne : ∀ x,(D x).Nonempty)
    (hzero : (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y))=∅) :
    Nonempty (F.NormalizedSplitSuccessor p q D) := by
  obtain ⟨n,Q,hcover,hQ,hcompat⟩ := (F.splitSystem p q).exists_crucial_expanded
    (fun y => w (SplitVariable.parent x y)) (F.splitSystem_compatible p q)
    (fun y => D (SplitVariable.parent x y)) (fun y => hne _) hzero
  exact ⟨⟨n,Q,hcover,hQ,hcompat⟩⟩

theorem NormalizedSplitSuccessor.progress
    (N : F.NormalizedSplitSuccessor p q D)
    (G : ForkData N.normalized.system (fun y => w (SplitVariable.parent x y)))
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D)
    (hpmin : F.congruenceAt p∈F.firstCharacteristic x)
    (hqmin : F.congruenceAt q∈F.firstCharacteristic x)
    (hpq : F.congruenceAt p≠F.congruenceAt q) :
    (∀ side : Fin 2,StrictStep optimalUpward (G.characteristic (.inl side)) (F.characteristic x)) ∧
    (∀ y : {y : X // y≠x},G.characteristic (.inr y)=F.characteristic y.val) ∧
    (∃ y : X,∃ hy : y≠x,Nonempty (OccurrenceAt P y) ∧
      Nonempty (OccurrenceAt N.normalized.system (.inr ⟨y,hy⟩))) ∧
    G.populationWeight<F.populationWeight := by
  refine ⟨?_,?_,?_,?_⟩
  · intro side
    fin_cases side
    · exact F.split_zero_characteristic_strict p q G hinjP D N.crucial N.identity_cover
        N.normalized.scope_injective hqmin
    · exact F.split_one_characteristic_strict p q G hinjP D N.crucial N.identity_cover
        N.normalized.scope_injective hpmin hpq
  · intro y
    exact F.split_other_characteristic_eq p q G hinjP D hP N.identity_cover N.crucial
      N.compatible N.normalized.scope_injective y.val y.property
  · exact F.exists_unchanged_occurrence_after_split p q hinjP D hP N.identity_cover N.crucial N.compatible
  · exact F.split_populationWeight_lt p q G hinjP D hP N.identity_cover N.crucial
      N.compatible N.normalized.scope_injective hpmin hqmin hpq

end ImpDichotomy.CSP.Heterogeneous.ForkData
