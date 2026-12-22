import ImpDichotomy.CSP.ComponentOutsideCharacteristics

/-!
# Actual sources of the old selected name's secondary T3 family

Component originals are excluded by their actual adjacency to the
retained old minimum. Every other secondary candidate is either strictly
above an old secondary minimum, or above the common optimal congruence
with a genuine bad outside record. This keeps the source's optimal mask
and its actual triggering record explicit in the mathematical proof.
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

theorem third_old_secondary_sources
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    ∀ a∈G.nonAdjacentCandidates (.inl x.val),
      (∃ b∈F.secondCharacteristic x.val,b<a) ∨
      (∃ p : OccurrenceAt P x.val,p.val.constraint∉F.componentConstraints root ∧
        ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
          F.congruenceAt p ∧ F.componentOptimalCongruence root x≤a) := by
  intro a ha
  have hfirst := F.third_old_firstCharacteristic_eq root hk hcycle G hinjP D hP hcover hQ
    hcompatible hinjQ x hadj
  rcases F.third_old_congruence_sources root hk hcycle G hinjP D hP hcover hQ hcompatible hinjQ x a ha.1 with
    ⟨p,hp,rfl⟩ | ⟨p,hp,hsub⟩ | hopt
  · apply False.elim
    exact ha.2 _ (hfirst.symm ▸ F.minComponentOccurrence_minimal root x)
      (F.component_occurrences_adjacent root hcycle p (F.minComponentOccurrence root x)
        hp (F.minComponentOccurrence_inside root x))
  · have hlt : F.congruenceAt p<a := by
      refine lt_iff_le_and_ne.mpr ⟨?_,?_⟩
      · intro b c hbc
        exact hsub ((chosenStableCover_strict (F.irreducibleAt p)).le
          (show (b,c)∈congruencePairs (F.congruenceAt p) from hbc))
      · intro heq
        have hproper := chosenStableCover_strict (F.irreducibleAt p)
        apply hproper.not_subset
        intro ab hab
        exact (congrArg congruencePairs heq).symm ▸ hsub hab
    obtain ⟨b,hb,hbp⟩ := exists_minimalMember_below
      (show F.congruenceAt p∈F.outsideCongruences root x.val from ⟨p,hp,rfl⟩)
    have hbsecond : b∈F.secondCharacteristic x.val := by
      change b∈minimalMembers (F.nonAdjacentCandidates x.val)
      rwa [F.nonAdjacentCandidates_eq_outsideCongruences root hcycle x hadj]
    exact Or.inl ⟨b,hbsecond,lt_of_le_of_lt hbp hlt⟩
  · exact Or.inr hopt

end ImpDichotomy.CSP.Heterogeneous.ForkData
