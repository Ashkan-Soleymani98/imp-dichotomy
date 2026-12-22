import ImpDichotomy.CSP.NamedCoverMoveScheduler
import ImpDichotomy.CSP.PhysicalStageChoices
import ImpDichotomy.CSP.PhysicalStageConnectivity
import ImpDichotomy.CSP.CrucialActiveFriendPaths
import ImpDichotomy.CSP.CoverCharacteristicScores

/-!
# No infinite evolution of the two concrete normalized cover moves

The states and successors are actual named crucial covers of one fixed
finite original algebra family. The proof builds their physical-name
population, derives its finite strength bound, connected overlapping
stages, scheduler descent and stabilization, and applies the proved8.29.
No infinite trace is inferred from the still-open general9.11/9.13 local
unsatisfiability assertions. A supplied next function is used only in the
explicit contradiction theorem below, so it can later be discharged by
the source local branches with their precise mutual induction inputs.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

open Algebra Relations CharacteristicOrder Population

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x} {D : ∀ x,Set (A x)}
  [Fintype X] [∀ x,Finite (A x)] [∀ x,Nonempty (A x)]

theorem score_bound (S : NamedCrucialCoverState P w D) (y : S.Variables) :
    S.score y≤characteristicStrengthBound w :=
  (strength_le _ _).trans (original_characteristic_card_le_bound (S.state.cover.parent y))

noncomputable def evolution
    (R : NamedCrucialCoverState P w D → Prop) (initial : {S // R S})
    (step : ∀ S,R S → S.Move) (preserve : ∀ S h,R ((step S h).next S)) :
    ℕ → {S // R S} :=
  Nat.rec initial (fun _ S => ⟨(step S.val S.property).next S.val,preserve S.val S.property⟩)

noncomputable def evolutionStages
    (R : NamedCrucialCoverState P w D → Prop) (initial : {S // R S})
    (step : ∀ S,R S → S.Move) (preserve : ∀ S h,R ((step S h).next S)) :
    NamedScoreStages (fun t => (evolution R initial step preserve t).val.Variables) :=
  namedScoreStagesOfMoves
    (fun t => inferInstance) (fun t => (evolution R initial step preserve t).val.names)
    (fun t => (evolution R initial step preserve t).val.score)
    (fun t => (step (evolution R initial step preserve t).val
      (evolution R initial step preserve t).property).parent _)
    (fun t => (evolution R initial step preserve t).val.system.Friends)
    (fun t v => System.Friends.refl _ v) (fun t _ _ h => h.symm)
    (fun t => (step (evolution R initial step preserve t).val
      (evolution R initial step preserve t).property).namedScoreMove _)

theorem false_of_total_actual_moves
    (R : NamedCrucialCoverState P w D → Prop) (initial : {S // R S})
    (step : ∀ S,R S → S.Move) (preserve : ∀ S h,R ((step S h).next S)) : False := by
  classical
  let states := evolution R initial step preserve
  let moves := fun t => step (states t).val (states t).property
  let T := evolutionStages R initial step preserve
  let stable := fun t => (states t).val.forks.IsStable
  let chosen := fun t => (moves t).chosen (states t).val
  let weight := fun t => (states t).val.forks.populationWeight
  apply T.false_of_local_finite_stage_schedule stable
    (fun t => (moves t).stableNameMove (states t).val) chosen weight
    (fun t => (moves t).chosen_strict (states t).val)
    (fun t => (moves t).weight_lt_of_none (states t).val)
    (fun t => (moves t).chosen_least (states t).val)
    (characteristicStrengthBound w) (fun t v => (states t).val.score_bound v)
  · apply T.physical_connected_of_active_paths
    intro t a b
    exact (states t).val.forks.active_friends_connected (states t).val.domains
      (states t).val.state.crucial a b
  · apply T.physical_overlap_of_common_name
    intro t
    exact (moves t).common_active_name (states t).val

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState
