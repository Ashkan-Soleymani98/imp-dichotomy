import ImpDichotomy.CSP.SplitPairForks
import ImpDichotomy.CSP.SplitAssignments

/-!
# Actual old-coordinate forks lift to the chosen T2 copy

Readback of an update of the selected physical copy is the corresponding
old-variable update.  Pullback of an old semantic fork therefore witnesses
the same fork of the concrete renamed original constraint.  Scope
inclusion identifies its actual old occurrence and its chosen split side.
-/

namespace ImpDichotomy.CSP.Heterogeneous.SplitVariable

variable {X : Type} {A : X → Type} [DecidableEq X]

theorem readAssignment_pullback (x : X) (side : Fin 2) (a : ∀ y, A y) :
    readAssignment x side (fun y => a (parent x y)) = a := by
  funext y
  exact castValue_assignment (parent_rename x side y) a

theorem readAssignment_update_selected (x : X) (side : Fin 2)
    (a : ∀ y : Variable x, A (parent x y)) (b : A x) :
    readAssignment x side (Function.update a (.inl side) b) =
      Function.update (readAssignment x side a) x b := by
  funext y
  by_cases hy : y = x
  · subst y
    rw [readAssignment_selected, Function.update_self, Function.update_self]
  · rw [readAssignment_other x side _ hy, Function.update_of_ne hy, readAssignment_other x side a hy]
    exact Function.update_of_ne (by intro h; cases h) _ _

theorem semanticFork_pullback (c : Constraint X A) (x : X) (side : Fin 2) :
    c.semanticFork x ⊆
      (c.renameVariables (parent x) (rename x side) (parent_rename x side)).semanticFork (.inl side) := by
  rintro ⟨a, b⟩ ⟨s, hsx, hs, hup⟩
  refine ⟨fun y => s (parent x y), hsx, ?_, ?_⟩
  · exact (c.renamed_pullback_satisfies_iff (parent x) (rename x side) (parent_rename x side) s).mpr hs
  · rw [Constraint.renamed_satisfies_iff]
    change c.Satisfies (readAssignment x side (Function.update (fun y => s (parent x y)) (.inl side) b))
    rw [readAssignment_update_selected, readAssignment_pullback]
    exact hup

end ImpDichotomy.CSP.Heterogeneous.SplitVariable

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X] [∀ y, Nonempty (A y)]
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ y, Finite (A y)]
    {x : X} (p q : OccurrenceAt P x)
    {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
    [∀ j, DecidableEq (Q.constraint j).Index]
    (G : ForkData Q (fun y => w (SplitVariable.parent x y)))

omit [∀ y, Finite (A y)] in
theorem exists_old_occurrence_of_split_weakening (side : Fin 2) (u : OccurrenceAt Q (.inl side))
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope) (j : Fin m)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent
      (SplitVariable.renamedConstraint P x (F.splitSide x (F.congruenceAt q)) j)) :
    ∃ v : OccurrenceAt P x, v.val.constraint = j ∧
      F.splitSide x (F.congruenceAt q) j = side ∧ F.congruenceAt v ≤ G.congruenceAt u := by
  have hxQ : Sum.inl side ∈ (Q.constraint u.val.constraint).scopeVariables := ⟨u.val.argument, u.property⟩
  obtain ⟨i, hi⟩ := hweak.1 hxQ
  change SplitVariable.rename x (F.splitSide x (F.congruenceAt q) j) ((P.constraint j).scope i) = .inl side at hi
  have hix : (P.constraint j).scope i = x := by
    have h := congrArg (SplitVariable.parent x) hi
    change SplitVariable.parent x
      (SplitVariable.rename x (F.splitSide x (F.congruenceAt q) j) ((P.constraint j).scope i)) = x at h
    simpa only [SplitVariable.parent_rename] using h
  have hside : F.splitSide x (F.congruenceAt q) j = side := by
    rw [hix, SplitVariable.rename_selected] at hi
    exact Sum.inl_injective hi
  let v : OccurrenceAt P x := ⟨⟨j, i⟩, hix⟩
  refine ⟨v, rfl, hside, ?_⟩
  intro a b hab
  apply (G.congruenceAt_iff_semanticFork u hinjQ a b).mpr
  have hold := (F.congruenceAt_iff_semanticFork v (hinjP j) a b).mp hab
  have hren := SplitVariable.semanticFork_pullback (P.constraint j) x side hold
  have hweak' : (Q.constraint u.val.constraint).WeakerOrEquivalent
      ((P.constraint j).renameVariables (SplitVariable.parent x) (SplitVariable.rename x side)
        (SplitVariable.parent_rename x side)) := by
    simpa only [SplitVariable.renamedConstraint, hside] using hweak
  exact Constraint.semanticFork_mono hweak'.2 (.inl side) hren

end ImpDichotomy.CSP.Heterogeneous.ForkData
