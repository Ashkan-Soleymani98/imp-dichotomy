import ImpDichotomy.CSP.ThirdOriginalForks
import ImpDichotomy.CSP.ThirdLinkSources
import ImpDichotomy.CSP.MinimalMemberRemoval

/-!
# Actual new-copy characteristic decrease in T1(T3), source 9.14(1)

Every actual T1 constraint is classified against its literal T3 source.
An outside original supplies an old outside congruence, which cannot be
the removed minimum. A copied least cover supplies a strictly larger
fork. Added stable-cover and optimal links also supply strict extensions,
with their actual outside records proved by finite-list inversion. The
checked removed-minimum argument therefore strictly decreases the first
characteristic at each new copy. No source-classification or numeric
progress premise is supplied.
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

private theorem third_link_refines_away_minimum
    (x : F.componentMinVariables root) (u : OccurrenceAt Q (.inr x))
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d)
    (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root))
    (he : entry∈F.componentLinks root hk hcycle)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent
      (ComponentCopy.linkConstraint (F.componentMinVariables root) entry)) :
    ∃ b∈F.coordinateCongruences x.val,b≤G.congruenceAt u ∧
      (b=F.congruenceAt (F.minComponentOccurrence root x) → b≠G.congruenceAt u) := by
  rcases F.componentLinks_sources root hk hcycle entry he with ⟨y,p,hp,hentry⟩ | ⟨y,p,hp,hbad,hentry⟩
  · rw [hentry] at hweak
    obtain ⟨i,hi⟩ := hweak.1 (show Sum.inr x∈(Q.constraint u.val.constraint).scopeVariables from
      ⟨u.val.argument,u.property⟩)
    change ![Sum.inl y.val,Sum.inr y] i=Sum.inr x at hi
    fin_cases i
    · cases hi
    · have hy : y=x := Sum.inr.inj hi
      subst y
      have hsub := G.third_link_subset_congruence (selected := F.componentMinVariables root)
        x u hinjQ (chosenStableCover (F.irreducibleAt p))
        (chosenStableCover_reflexive (F.irreducibleAt p))
        (fun _ _ h => chosenStableCover_symm (F.irreducibleAt p) h) hweak
      have hstrict := (chosenStableCover_strict (F.irreducibleAt p)).trans_le hsub
      refine ⟨F.congruenceAt p,⟨p,rfl⟩,(fun a b hab =>
        show (a,b)∈congruencePairs (G.congruenceAt u) from
          hstrict.le (show (a,b)∈congruencePairs (F.congruenceAt p) from hab)),?_⟩
      intro _ heq
      exact hstrict.ne (congrArg congruencePairs heq)
  · rw [hentry] at hweak
    obtain ⟨i,hi⟩ := hweak.1 (show Sum.inr x∈(Q.constraint u.val.constraint).scopeVariables from
      ⟨u.val.argument,u.property⟩)
    change ![Sum.inl y.val,Sum.inr y] i=Sum.inr x at hi
    fin_cases i
    · cases hi
    · have hy : y=x := Sum.inr.inj hi
      subst y
      have hsub := G.third_link_subset_congruence (selected := F.componentMinVariables root)
        x u hinjQ (congruencePairs (F.componentOptimalCongruence root x))
        (fun a => (F.componentOptimalCongruence root x).setoid.refl a)
        (fun _ _ h => (F.componentOptimalCongruence root x).setoid.symm h) hweak
      have hle : F.componentOptimalCongruence root x≤G.congruenceAt u := fun a b hab => hsub hab
      have hstrict := lt_of_lt_of_le
        (F.componentOptimalCongruence_strict_of_bad_outside root hk hcycle x p hbad hadj) hle
      let b := F.congruenceAt (F.minComponentOccurrence root x)
      exact ⟨b,⟨F.minComponentOccurrence root x,rfl⟩,hstrict.le,fun _ => hstrict.ne⟩

theorem third_copy_refines_away_minimum
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x))
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    ∀ a∈G.coordinateCongruences (.inr x),∃ b∈F.coordinateCongruences x.val,b≤a ∧
      (b=F.congruenceAt (F.minComponentOccurrence root x) → b≠a) := by
  rintro a ⟨u,rfl⟩
  obtain ⟨_,j,hweak⟩ := hQ.identity_cover_constraint_weakening hcover u.val.constraint
  revert hweak
  refine Fin.addCases ?_ ?_ j
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro j hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_original] at hweak
      have hjout : j∉F.componentList root := by
        intro hj
        obtain ⟨i,hi⟩ := hweak.1 (show Sum.inr x∈(Q.constraint u.val.constraint).scopeVariables from
          ⟨u.val.argument,u.property⟩)
        change ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j
          ((P.constraint j).scope i)=Sum.inr x at hi
        rw [ComponentCopy.renameFor,if_pos hj] at hi
        cases hi
      have hweak' : (Q.constraint u.val.constraint).WeakerOrEquivalent
          ((P.constraint j).renameVariables (ComponentCopy.parent (F.componentMinVariables root))
            (ComponentCopy.copy (F.componentMinVariables root))
            (ComponentCopy.parent_copy (F.componentMinVariables root))) := by
        have hfun : ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j=
            ComponentCopy.copy (F.componentMinVariables root) := funext (fun _ => if_neg hjout)
        simpa only [ComponentCopy.originalConstraint,hfun] using hweak
      obtain ⟨p,hpj,hle⟩ := F.exists_old_congruence_of_copied_original_weakening
        (F.componentMinVariables root) G x u hinjP (hinjQ u.val.constraint) j hweak'
      have hpout : p.val.constraint∉F.componentConstraints root := by
        rw [hpj]
        exact fun h => hjout ((F.mem_componentList root j).mpr h)
      have hne := F.outside_congruence_ne_component_minimum root
        (F.minComponentOccurrence root x) p (F.minComponentOccurrence_inside root x)
        (F.minComponentOccurrence_minimal root x) hpout hadj
      exact ⟨F.congruenceAt p,⟨p,rfl⟩,hle,fun heq => (hne heq).elim⟩
    · intro j hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_covered] at hweak
      obtain ⟨p,_,hstrict⟩ := F.exists_old_strict_congruence_of_copied_cover_weakening
        (F.componentMinVariables root) G x u hinjP (hinjQ u.val.constraint) _ hweak
      exact ⟨F.congruenceAt p,⟨p,rfl⟩,(fun a b hab =>
        show (a,b)∈congruencePairs (G.congruenceAt u) from
          hstrict.le (show (a,b)∈congruencePairs (F.congruenceAt p) from hab)),
        fun _ heq => hstrict.ne (congrArg congruencePairs heq)⟩
  · intro j hweak
    rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_link] at hweak
    exact F.third_link_refines_away_minimum root hk hcycle G x u (hinjQ u.val.constraint) hadj
      _ (List.get_mem _ j) hweak

theorem third_copy_characteristic_strict
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x))
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    StrictStep optimalUpward (G.characteristic (.inr x)) (F.characteristic x.val) :=
  characteristic_strict_of_removed_minimal optimalUpward (F.minComponentOccurrence_minimal root x)
    (F.third_copy_refines_away_minimum root hk hcycle G hinjP D hQ hcover hinjQ x hadj)
    (G.secondCharacteristic (.inr x)) (F.secondCharacteristic x.val)

end ImpDichotomy.CSP.Heterogeneous.ForkData
