import ImpDichotomy.CSP.DoubleCopyBridgeGadget

/-!
# The selected copied fork is an actual original component occurrence

The selected table is exactly the original critical table under the
displayed prime renaming. Its parent predicate is therefore the actual
original predicate. Semantic forks identify its coordinate congruence
with a genuine original occurrence at the literal parent variable,
without assuming an argument-order or congruence correspondence.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem selected_parent_predicate_eq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    ((selectedConstraint F root hk hcycle r).pushForward (parent F root)).predicate=
      (P.constraint ((F.componentList root).get r)).predicate := by
  rw [selectedConstraint_eq,copied_selected_original]
  exact Constraint.renamed_parent_predicate_eq _ _ _ _

theorem selected_parent_scope_eq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    Set.range ((selectedConstraint F root hk hcycle r).pushForward (parent F root)).scope=
      Set.range (P.constraint ((F.componentList root).get r)).scope := by
  rw [selectedConstraint_eq,copied_selected_original]
  rw [Constraint.renamed_parent_scope_eq]

theorem selected_parent_scope_injective (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    Function.Injective ((selectedConstraint F root hk hcycle r).pushForward (parent F root)).scope := by
  rw [selectedConstraint_eq,copied_selected_original,Constraint.renamed_parent_scope_eq]
  exact hinj _

theorem selectedFork_exists_original_occurrence [∀ x,Nonempty (A x)]
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    ∃ p : OccurrenceAt P (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      p.val.constraint∈F.componentConstraints root ∧ selectedFork F root hk hcycle r i=F.congruenceAt p := by
  classical
  let C := (selectedConstraint F root hk hcycle r).pushForward (parent F root)
  let x := parent F root ((selectedConstraint F root hk hcycle r).scope i)
  have hx : x∈Set.range (P.constraint ((F.componentList root).get r)).scope := by
    rw [←selected_parent_scope_eq F root hk hcycle r]
    exact ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hx
  let p : OccurrenceAt P x := ⟨⟨(F.componentList root).get r,j⟩,hj⟩
  refine ⟨p,(F.mem_componentList root _).mp (List.get_mem _ r),?_⟩
  apply OperationCongruence.ext
  intro a b
  change (a,b)∈coordinateFork C.relation i ↔ (F.congruenceAt p).setoid.r a b
  rw [C.coordinateFork_eq_semanticFork (selected_parent_scope_injective F root hk hcycle r hinj) i]
  rw [F.congruenceAt_iff_semanticFork p (hinj _)]
  rw [Constraint.semanticFork_eq_of_predicate_eq (selected_parent_predicate_eq F root hk hcycle r)]
  rfl

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
