import ImpDichotomy.CSP.ThirdFriendships

/-!
# An actual old variable survives T1(T3), source 9.14(5)

The source's reduced component solution and the original cruciality
exclude a connected original fork graph. Thus its chosen constraint has
an actual argument, even with nullaries represented literally. Exact
original retention preserves that argument's proper reflexive fork and
forces an occurrence of the same old name in T1(T3). No variable is
inferred merely from a declaration or a nonempty constraint index set.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
  {Q : System (ComponentCopy.Variable (F.componentMinVariables root))
    (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))

theorem not_connected_of_crucial_component_reduced_solution
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcomponent : ((F.componentSystem root).restrictedSolutions D).Nonempty) : ¬F.IsConnected := by
  intro hconnected
  obtain ⟨a,ha,haD⟩ := hcomponent
  have hsolution : a∈P.restrictedSolutions D := by
    refine ⟨?_,haD⟩
    intro j
    have hj : j∈F.componentList root := (F.mem_componentList root j).mpr (hconnected root j)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
    have h := ha i
    change (P.constraint ((F.componentList root).get i)).Satisfies a at h
    rwa [hi] at h
  rw [(hP.constraint root).unsatisfiable] at hsolution
  exact hsolution

include G in
theorem third_has_common_occurring_variable
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcomponent : ((F.componentSystem root).restrictedSolutions D).Nonempty)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope) :
    ∃ x,P.Occurs x ∧ Q.Occurs (.inl x) := by
  have hnot := F.not_connected_of_crucial_component_reduced_solution root D hP hcomponent
  obtain ⟨i⟩ := F.nonempty_index_of_crucial_not_connected hP hnot root
  let p : OccurrenceAt P ((P.constraint root).scope i) := ⟨⟨root,i⟩,rfl⟩
  obtain ⟨u,_⟩ := F.third_component_coordinateCongruence_retained root hk hcycle G hinjP D hP
    hcover hQ hcompatible hinjQ p (F.componentConstraints_root root)
  exact ⟨_,⟨p⟩,⟨u⟩⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
