import ImpDichotomy.CSP.CrucialMoveEvolution
import ImpDichotomy.CSP.CrucialStateChoices

/-!
# Concrete local-unsatisfiability branches imply a terminal cover

This is the population/assembly part of source9.6. The premises below
are literal T2/T3 restricted-unsatisfiability assertions, not a supplied
cover progress or solver principle. Their general source9.11/9.13 proofs
still have the earlier9.5 / smaller-final9.9 dependencies tracked in the
separate local modules. T1 normalization, onto parent composition and
the impossibility of infinite actual moves are all discharged here.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

open Algebra Relations CharacteristicOrder Population

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x} {D : ∀ x,Set (A x)}
  [Fintype X] [∀ x,Finite (A x)] [∀ x,Nonempty (A x)]

def HasTerminal (S : NamedCrucialCoverState P w D) : Prop :=
  Nonempty (NonSubdirectLinkedConnectedSelection S.system S.operation)

def SplitUnsatisfiable (S : NamedCrucialCoverState P w D) : Prop :=
  ∀ x,∀ p q : OccurrenceAt S.system x,
    S.forks.congruenceAt p∈S.forks.firstCharacteristic x →
    S.forks.congruenceAt q∈S.forks.firstCharacteristic x →
    ¬AreAdjacent (S.forks.congruenceAt p) (S.forks.congruenceAt q) →
    S.forks.congruenceAt p≠S.forks.congruenceAt q →
      (S.forks.splitSystem p q).restrictedSolutions
        (fun y => S.domains (SplitVariable.parent x y))=∅

def ThirdUnsatisfiable (S : NamedCrucialCoverState P w D) (hk : 0<k)
    (hcycle : S.system.IsPathCycleConsistent) : Prop :=
  ∀ root : Fin S.state.cover.count,∀ x : S.forks.componentMinVariables root,
    ¬S.forks.IsStable x.val →
    (∀ y,¬S.forks.IsStable y → S.names.name x.val≤S.names.name y) →
    S.forks.MinimalCongruencesAdjacent →
    IsSubdirectRelation (S.forks.componentSystem root).Solutions →
    ((S.forks.componentSystem root).restrictedSolutions S.domains).Nonempty →
      (S.forks.thirdCoverSystem root hk hcycle).restrictedSolutions
        (fun y => S.domains (ComponentCopy.parent (S.forks.componentMinVariables root) y))=∅

theorem exists_move_or_terminal
    (S : NamedCrucialCoverState P w D) (hk : 0<k) (hcycle : S.system.IsPathCycleConsistent)
    (hne : ∀ x,(D x).Nonempty)
    (hfork : ∀ C : CrucialCoverState P w D,ForkData C.cover.system (fun y => w (C.cover.parent y)))
    (hchoice : S.forks.NextComponentAlternatives S.domains S.names.name)
    (hsplit : S.SplitUnsatisfiable) (hthird : S.ThirdUnsatisfiable hk hcycle) :
    S.HasTerminal ∨ Nonempty S.Move := by
  classical
  rcases hchoice with hsplitCase | hterminal | hthirdCase
  · obtain ⟨x,p,q,hp,hq,hnotadj,hpq⟩ := hsplitCase
    obtain ⟨N⟩ := S.forks.exists_normalizedSplitSuccessor p q S.domains
      (fun y => hne (S.state.cover.parent y)) (hsplit x p q hp hq hnotadj hpq)
    let E := ForkData.NormalizedSplitSuccessor.toCover S.forks p q S.domains N
      S.state.cover.normalized.scope_injective
    let C := S.state.afterDirect E
      (ForkData.NormalizedSplitSuccessor.parent_surjective S.forks p q S.domains N
        S.state.cover.normalized.scope_injective) N.crucial
    let G := hfork C
    exact Or.inr ⟨.split p q N G hp hq hpq⟩
  · exact Or.inl hterminal
  · obtain ⟨hadj,x,p,hx,hleast,hp,hxmin,hsub,hsat⟩ := hthirdCase
    let root := p.val.constraint
    let z : S.forks.componentMinVariables root := ⟨x,hxmin⟩
    obtain ⟨N⟩ := S.forks.exists_normalizedThirdSuccessor root hk hcycle S.domains
      (fun y => hne (S.state.cover.parent y)) (hthird root z hx hleast hadj hsub hsat)
    let E := ForkData.NormalizedThirdSuccessor.toCover S.forks root hk hcycle S.domains N
      S.state.cover.normalized.scope_injective
    let C := S.state.afterDirect E
      (ForkData.NormalizedThirdSuccessor.parent_surjective S.forks root hk hcycle S.domains N
        S.state.cover.normalized.scope_injective) N.crucial
    let G := hfork C
    exact Or.inr ⟨.third root hk hcycle N G z hx hleast hsat (fun y => hadj y.val)⟩

theorem exists_terminal_of_concrete_unsat_branches
    (initial : NamedCrucialCoverState P w D) (hk : 0<k) (hne : ∀ x,(D x).Nonempty)
    (hfork : ∀ C : CrucialCoverState P w D,ForkData C.cover.system (fun y => w (C.cover.parent y)))
    (hcycle : ∀ S : NamedCrucialCoverState P w D,S.system.IsPathCycleConsistent)
    (hchoice : ∀ S : NamedCrucialCoverState P w D,S.forks.NextComponentAlternatives S.domains S.names.name)
    (hsplit : ∀ S : NamedCrucialCoverState P w D,S.SplitUnsatisfiable)
    (hthird : ∀ S : NamedCrucialCoverState P w D,S.ThirdUnsatisfiable hk (hcycle S)) :
    ∃ S : NamedCrucialCoverState P w D,S.HasTerminal := by
  classical
  by_contra hnone
  have hnot : ∀ S : NamedCrucialCoverState P w D,¬S.HasTerminal := by
    intro S hS
    exact hnone ⟨S,hS⟩
  have hmove : ∀ S : NamedCrucialCoverState P w D,Nonempty S.Move := by
    intro S
    exact (S.exists_move_or_terminal hk (hcycle S) hne hfork (hchoice S) (hsplit S) (hthird S)).resolve_left (hnot S)
  exact false_of_total_actual_moves (fun _ : NamedCrucialCoverState P w D => True) ⟨initial,trivial⟩
    (fun S _ => Classical.choice (hmove S)) (fun _ _ => trivial)

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState
