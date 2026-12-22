import ImpDichotomy.CSP.NormalizedCoverChains
import ImpDichotomy.CSP.CrucialConnectedness

/-!
# Actual normalized crucial covers used as source-9.6 states

The initial state is constructed by the proved finite T1 normalization,
keeping the original variable type and the identity parent. A state
retains an actual normalized system, onto parent map, and actual
cruciality in the copied domains. Connectedness of any numbered state
would force connectedness of the original crucial instance by the
checked source-8.25 bridge argument. No next-state or termination
principle is included in this data.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x}

structure CrucialCoverState (P : System X A m) (w : ∀ x,(Fin k → A x) → A x)
    (D : ∀ x,Set (A x)) where
  cover : NormalizedExpandedCover P w
  parent_surjective : Function.Surjective cover.parent
  crucial : cover.system.IsCrucial (fun y => w (cover.parent y)) (fun y => D (cover.parent y))

theorem System.IsCrucial.exists_initial_coverState
    [Fintype X] [DecidableEq X] [∀ x,Finite (A x)]
    [∀ j,DecidableEq (P.constraint j).Index]
    {D : ∀ x,Set (A x)} (hcr : P.IsCrucial w D)
    (hcompatible : P.PreservedBy w) (hne : ∀ x,(D x).Nonempty) :
    Nonempty (CrucialCoverState P w D) := by
  classical
  have hzero : P.restrictedSolutions D=∅ := (hcr.constraint (Classical.choice hcr.nonempty)).unsatisfiable
  obtain ⟨n,Q,hcover,hQ,hcompat⟩ := P.exists_crucial_expanded w hcompatible D hne hzero
  let C : NormalizedExpandedCover P w := {
    Variables := X
    finite := inferInstance
    decidableEq := inferInstance
    parent := id
    count := n
    normalized := Q
    covering := hcover
    compatible := hcompat
  }
  exact ⟨⟨C,Function.surjective_id,hQ⟩⟩

namespace CrucialCoverState

variable {D : ∀ x,Set (A x)} (S : CrucialCoverState P w D)

theorem numbered_crucial :
    S.cover.numberedSystem.IsCrucial (fun y => w (S.cover.numberedParent y))
      (fun y => D (S.cover.numberedParent y)) :=
  S.cover.numbered_crucial D S.crucial

noncomputable def afterNumbered
    (E : NormalizedExpandedCover S.cover.numberedSystem (fun y => w (S.cover.numberedParent y)))
    (honto : Function.Surjective E.parent)
    (hcr : E.system.IsCrucial (fun y => w (S.cover.numberedParent (E.parent y)))
      (fun y => D (S.cover.numberedParent (E.parent y)))) : CrucialCoverState P w D where
  cover := S.cover.afterNumbered E
  parent_surjective := S.cover.afterNumbered_parent_surjective E S.parent_surjective honto
  crucial := hcr

theorem numbered_not_connected [DecidableEq X] [∀ x,Finite (A x)] [∀ x,Nonempty (A x)]
    [∀ j,DecidableEq (P.constraint j).Index]
    (F : ForkData P w) (hP : P.IsCrucial w D) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hnot : ¬F.IsConnected)
    (G : ForkData S.cover.numberedSystem (fun y => w (S.cover.numberedParent y))) :
    ¬G.IsConnected := by
  intro hconnected
  have hQ := S.numbered_crucial
  have hzero := (hQ.constraint (Classical.choice hQ.nonempty)).unsatisfiable
  exact hnot (F.connected_of_unsatisfiable_expanded_cover hP hcycle hinj G
    S.cover.numbered_cover hzero hconnected)

end CrucialCoverState

end ImpDichotomy.CSP.Heterogeneous
