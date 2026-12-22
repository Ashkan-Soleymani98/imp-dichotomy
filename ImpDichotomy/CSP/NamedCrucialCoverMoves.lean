import ImpDichotomy.CSP.DirectCoverChains
import ImpDichotomy.CSP.LocalStableNameMoves
import ImpDichotomy.CSP.OccurrenceCharacteristicStrength

/-!
# Concrete named crucial states and the two literal normalized moves

Each move stores an actual normalized T2/T3 successor. Its next original
cover is constructed by actual expanded-cover composition, retaining the
literal variable sum type. Fork data are certificates for these actual
tables; in the induction they come from the checked smaller-final IH.
This file does not assume that a general unsatisfiable successor exists.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations CharacteristicOrder Population

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x} {D : ∀ x,Set (A x)}

structure NamedCrucialCoverState (P : System X A m) (w : ∀ x,(Fin k → A x) → A x)
    (D : ∀ x,Set (A x)) where
  state : CrucialCoverState P w D
  forks : ForkData state.cover.system (fun y => w (state.cover.parent y))
  names : FiniteVariableNames state.cover.Variables

namespace NamedCrucialCoverState

abbrev Variables (S : NamedCrucialCoverState P w D) := S.state.cover.Variables
abbrev system (S : NamedCrucialCoverState P w D) := S.state.cover.system
abbrev operation (S : NamedCrucialCoverState P w D) := fun y => w (S.state.cover.parent y)
abbrev domains (S : NamedCrucialCoverState P w D) := fun y => D (S.state.cover.parent y)

noncomputable def score (S : NamedCrucialCoverState P w D) [∀ x,Finite (A x)] (y : S.Variables) : ℕ :=
  strength optimalUpward (S.forks.characteristic y)

variable [∀ x,Finite (A x)] [∀ x,Nonempty (A x)] (S : NamedCrucialCoverState P w D)

noncomputable def afterSplit {x : S.Variables} (p q : OccurrenceAt S.system x)
    (N : S.forks.NormalizedSplitSuccessor p q S.domains)
    (G : ForkData N.normalized.system (fun y => S.operation (SplitVariable.parent x y))) :
    NamedCrucialCoverState P w D where
  state := S.state.afterDirect
    (ForkData.NormalizedSplitSuccessor.toCover S.forks p q S.domains N S.state.cover.normalized.scope_injective)
    (ForkData.NormalizedSplitSuccessor.parent_surjective S.forks p q S.domains N S.state.cover.normalized.scope_injective)
    N.crucial
  forks := G
  names := S.names.split x

noncomputable def afterThird
    (root : Fin S.state.cover.count) (hk : 0<k) (hcycle : S.system.IsPathCycleConsistent)
    (N : S.forks.NormalizedThirdSuccessor root hk hcycle S.domains)
    (G : ForkData N.normalized.system
      (fun y => S.operation (ComponentCopy.parent (S.forks.componentMinVariables root) y))) :
    NamedCrucialCoverState P w D where
  state := S.state.afterDirect
    (ForkData.NormalizedThirdSuccessor.toCover S.forks root hk hcycle S.domains N S.state.cover.normalized.scope_injective)
    (ForkData.NormalizedThirdSuccessor.parent_surjective S.forks root hk hcycle S.domains N S.state.cover.normalized.scope_injective)
    N.crucial
  forks := G
  names := S.names.third (S.forks.componentMinVariables root)

inductive Move : Type 1 where
  | split {x : S.Variables} (p q : OccurrenceAt S.system x)
      (N : S.forks.NormalizedSplitSuccessor p q S.domains)
      (G : ForkData N.normalized.system (fun y => S.operation (SplitVariable.parent x y)))
      (hp : S.forks.congruenceAt p∈S.forks.firstCharacteristic x)
      (hq : S.forks.congruenceAt q∈S.forks.firstCharacteristic x)
      (hpq : S.forks.congruenceAt p≠S.forks.congruenceAt q) : Move
  | third (root : Fin S.state.cover.count) (hk : 0<k) (hcycle : S.system.IsPathCycleConsistent)
      (N : S.forks.NormalizedThirdSuccessor root hk hcycle S.domains)
      (G : ForkData N.normalized.system
        (fun y => S.operation (ComponentCopy.parent (S.forks.componentMinVariables root) y)))
      (x : S.forks.componentMinVariables root) (hx : ¬S.forks.IsStable x.val)
      (hleast : ∀ y,¬S.forks.IsStable y → S.names.name x.val≤S.names.name y)
      (hcomponent : ((S.forks.componentSystem root).restrictedSolutions S.domains).Nonempty)
      (hadj : ∀ y : S.forks.componentMinVariables root,
        ∀ c∈S.forks.firstCharacteristic y.val,∀ d∈S.forks.firstCharacteristic y.val,AreAdjacent c d) : Move

namespace Move

noncomputable def next (M : S.Move) : NamedCrucialCoverState P w D :=
  match M with
  | .split p q N G _ _ _ => S.afterSplit p q N G
  | .third root hk hcycle N G _ _ _ _ _ => S.afterThird root hk hcycle N G

noncomputable def parent (M : S.Move) : (M.next S).Variables → S.Variables :=
  match M with
  | .split (x := x) _ _ _ _ _ _ _ => SplitVariable.parent x
  | .third root _ _ _ _ _ _ _ _ _ => ComponentCopy.parent (S.forks.componentMinVariables root)

theorem namedScoreMove (M : S.Move) :
    NamedScoreMove S.names (M.next S).names S.score (M.next S).score (M.parent S)
      S.system.Friends (M.next S).system.Friends := by
  cases M with
  | split p q N G hp hq hpq =>
    exact N.namedScoreMove S.forks p q S.domains G S.names S.state.cover.normalized.scope_injective S.state.crucial hp hq hpq
  | third root hk hcycle N G x hx hleast hcomponent hadj =>
    exact N.namedScoreMove S.forks root hk hcycle S.domains G S.names
      S.state.cover.normalized.scope_injective S.state.crucial hcomponent hadj

theorem stableNameMove (M : S.Move) :
    StableNameMove S.names (M.next S).names (M.parent S) S.forks.IsStable
      (M.next S).forks.IsStable (M.next S).system.Friends := by
  cases M with
  | split p q N G _ _ _ =>
    exact N.stableNameMove S.forks p q S.domains G S.names S.state.cover.normalized.scope_injective S.state.crucial
  | third root hk hcycle N G _ _ _ _ _ =>
    exact N.stableNameMove S.forks root hk hcycle S.domains G S.names S.state.cover.normalized.scope_injective S.state.crucial

end Move
end NamedCrucialCoverState
end ImpDichotomy.CSP.Heterogeneous
