import ImpDichotomy.CSP.NamedScoreStages
import ImpDichotomy.CSP.CoverStabilityPersistence

/-!
# Checked local name/score metadata for both actual normalized cover moves

The source9.12/9.14 comparisons and the literal split/copy name maps
give every local field of `NamedScoreStages`. These are constructors
from the actual normalized successors, rather than a supplied cover
progress principle. The existence of the general T2/T3 unsatisfiable
successors is a separate source9.11/9.13 obligation.
-/

namespace ImpDichotomy.CSP.Population

open Heterogeneous

structure NamedScoreMove {X Y : Type} (old : FiniteVariableNames X) (next : FiniteVariableNames Y)
    (score : X → ℕ) (nextScore : Y → ℕ) (parent : Y → X)
    (edge : X → X → Prop) (nextEdge : Y → Y → Prop) : Prop where
  bound_le : old.bound≤next.bound
  score_parent_le : ∀ y,nextScore y≤score (parent y)
  old_parent_name : ∀ y,next.name y<old.bound → old.name (parent y)=next.name y
  fresh_score_lt : ∀ y,old.bound≤next.name y → nextScore y<score (parent y)
  edge_parents : ∀ u v,nextEdge u v → edge (parent u) (parent v)

noncomputable def namedScoreStagesOfMoves {Variable : ℕ → Type}
    (hfinite : ∀ t,Finite (Variable t))
    (names : ∀ t,FiniteVariableNames (Variable t)) (score : ∀ t,Variable t → ℕ)
    (parent : ∀ t,Variable (t+1) → Variable t) (edge : ∀ t,Variable t → Variable t → Prop)
    (hrefl : ∀ t v,edge t v v) (hsymm : ∀ t,Symmetric (edge t))
    (move : ∀ t,NamedScoreMove (names t) (names (t+1)) (score t) (score (t+1))
      (parent t) (edge t) (edge (t+1))) : NamedScoreStages Variable where
  finite := hfinite
  names := names
  bound_step := fun t => (move t).bound_le
  score := score
  parent := parent
  score_parent_le := fun t => (move t).score_parent_le
  old_parent_name := fun t => (move t).old_parent_name
  fresh_score_lt := fun t => (move t).fresh_score_lt
  edge := edge
  edge_refl := hrefl
  edge_symm := hsymm
  edge_parents := fun t => (move t).edge_parents

end ImpDichotomy.CSP.Population

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder Population

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem NormalizedSplitSuccessor.namedScoreMove
    {x : X} (p q : OccurrenceAt P x) (D : ∀ x,Set (A x))
    (N : F.NormalizedSplitSuccessor p q D)
    (G : ForkData N.normalized.system (fun y => w (SplitVariable.parent x y)))
    (names : FiniteVariableNames X)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D)
    (hp : F.congruenceAt p∈F.firstCharacteristic x)
    (hq : F.congruenceAt q∈F.firstCharacteristic x)
    (hpq : F.congruenceAt p≠F.congruenceAt q) :
    NamedScoreMove names (names.split x)
      (fun y => strength optimalUpward (F.characteristic y))
      (fun y => strength optimalUpward (G.characteristic y))
      (SplitVariable.parent x) P.Friends N.normalized.system.Friends := by
  obtain ⟨hchildren,hold,_,_⟩ := N.progress F p q D G hinj hP hp hq hpq
  refine ⟨Nat.le_add_right _ _,?_,?_,?_,?_⟩
  · rintro (i | y)
    · exact (strength_strict_mono optimalUpward_closed (hchildren i)).le
    · change strength optimalUpward (G.characteristic (.inr y))≤
        strength optimalUpward (F.characteristic y.val)
      rw [hold y]
  · intro y hy
    obtain ⟨z,rfl⟩ := (names.split_name_lt_old_bound_iff x y).mp hy
    rfl
  · rintro (i | y) hy
    · exact strength_strict_mono optimalUpward_closed (hchildren i)
    · have hlt := names.lt_bound y.val
      change names.bound≤names.name y.val at hy
      omega
  · intro u v h
    exact ((F.splitSystem_expanded p q hinj).trans N.identity_cover).friend_parents h

theorem NormalizedThirdSuccessor.namedScoreMove
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent) (D : ∀ x,Set (A x))
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (G : ForkData N.normalized.system (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (names : FiniteVariableNames X)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D)
    (hcomponent : ((F.componentSystem root).restrictedSolutions D).Nonempty)
    (hadj : ∀ x : F.componentMinVariables root,
      ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    NamedScoreMove names (names.third (F.componentMinVariables root))
      (fun y => strength optimalUpward (F.characteristic y))
      (fun y => strength optimalUpward (G.characteristic y))
      (ComponentCopy.parent (F.componentMinVariables root)) P.Friends N.normalized.system.Friends := by
  obtain ⟨hfresh,hold,_,_,_⟩ := N.progress F root hk hcycle D G hinj hP hcomponent hadj
  refine ⟨Nat.le_add_right _ _,?_,?_,?_,?_⟩
  · rintro (y | y)
    · exact strength_mono optimalUpward_closed (hold y)
    · exact (strength_strict_mono optimalUpward_closed (hfresh y)).le
  · intro y hy
    obtain ⟨z,rfl⟩ := (names.third_name_lt_old_bound_iff (F.componentMinVariables root) y).mp hy
    rfl
  · rintro (y | y) hy
    · have hlt := names.lt_bound y
      change names.bound≤names.name y at hy
      omega
    · exact strength_strict_mono optimalUpward_closed (hfresh y)
  · intro u v h
    exact ((F.thirdCoverSystem_expanded root hk hcycle hinj).trans N.identity_cover).friend_parents h

end ImpDichotomy.CSP.Heterogeneous.ForkData
