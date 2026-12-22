import ImpDichotomy.CSP.SplitOriginalForks
import ImpDichotomy.CSP.SplitOriginalRetention

/-!
# Exact fork readback for old and split variable names

Updating an unchanged original name commutes with the actual section
readback, just as updating the selected copy does.  Thus every renamed
constraint has exactly the old semantic fork at each corresponding name.
A proper reflexive semantic fork forces that physical variable to occur
in the actual scope.  These facts turn actual predicate retention into
equality of the original and new coordinate congruences.
-/

namespace ImpDichotomy.CSP.Heterogeneous.SplitVariable

variable {X : Type} {A : X → Type} [DecidableEq X]

theorem readAssignment_update_other (x y : X) (hy : y ≠ x) (side : Fin 2)
    (a : ∀ z : Variable x, A (parent x z)) (b : A y) :
    readAssignment x side (Function.update a (.inr ⟨y, hy⟩) b) =
      Function.update (readAssignment x side a) y b := by
  funext z
  by_cases hzy : z = y
  · subst z
    rw [readAssignment_other x side _ hy, Function.update_self, Function.update_self]
  · by_cases hzx : z = x
    · subst z
      have hnames : (Sum.inl side : Variable x) ≠ .inr ⟨y, hy⟩ := by intro h; cases h
      rw [readAssignment_selected, Function.update_of_ne hnames, Function.update_of_ne hzy,
        readAssignment_selected]
    · rw [readAssignment_other x side _ hzx, Function.update_of_ne hzy, readAssignment_other x side a hzx]
      have hnames : (Sum.inr ⟨z, hzx⟩ : Variable x) ≠ .inr ⟨y, hy⟩ := by
        intro h
        exact hzy (congrArg (parent x) h)
      exact Function.update_of_ne hnames _ _

theorem semanticFork_renamed_selected (c : Constraint X A) (x : X) (side : Fin 2) :
    (c.renameVariables (parent x) (rename x side) (parent_rename x side)).semanticFork (.inl side) =
      c.semanticFork x := by
  apply Set.Subset.antisymm
  · rintro ⟨a, b⟩ ⟨s, hsx, hs, hup⟩
    refine ⟨readAssignment x side s, ?_, ?_, ?_⟩
    · rw [readAssignment_selected]
      exact hsx
    · exact (c.renamed_satisfies_iff _ _ _ s).mp hs
    · have h := (c.renamed_satisfies_iff _ _ _ _).mp hup
      change c.Satisfies (readAssignment x side (Function.update s (.inl side) b)) at h
      rwa [readAssignment_update_selected] at h
  · exact semanticFork_pullback c x side

theorem semanticFork_renamed_other (c : Constraint X A) (x y : X) (hy : y ≠ x) (side : Fin 2) :
    (c.renameVariables (parent x) (rename x side) (parent_rename x side)).semanticFork (.inr ⟨y, hy⟩) =
      c.semanticFork y := by
  apply Set.Subset.antisymm
  · rintro ⟨a, b⟩ ⟨s, hsy, hs, hup⟩
    refine ⟨readAssignment x side s, ?_, ?_, ?_⟩
    · rw [readAssignment_other x side s hy]
      exact hsy
    · exact (c.renamed_satisfies_iff _ _ _ s).mp hs
    · have h := (c.renamed_satisfies_iff _ _ _ _).mp hup
      change c.Satisfies (readAssignment x side (Function.update s (.inr ⟨y, hy⟩) b)) at h
      rwa [readAssignment_update_other] at h
  · rintro ⟨a, b⟩ ⟨s, hsy, hs, hup⟩
    refine ⟨fun z => s (parent x z), hsy, ?_, ?_⟩
    · exact (c.renamed_pullback_satisfies_iff _ _ _ s).mpr hs
    · rw [Constraint.renamed_satisfies_iff]
      change c.Satisfies (readAssignment x side (Function.update (fun z => s (parent x z)) (.inr ⟨y, hy⟩) b))
      rw [readAssignment_update_other, readAssignment_pullback]
      exact hup

end ImpDichotomy.CSP.Heterogeneous.SplitVariable

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X : Type} {A : X → Type} [DecidableEq X]

theorem semanticFork_eq_univ_of_not_occurs (c : Constraint X A) (x : X)
    (hne : c.predicate.Nonempty) (hnot : x ∉ c.scopeVariables) : c.semanticFork x = Set.univ := by
  obtain ⟨s, hs⟩ := hne
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  have hs' := c.satisfies_update_of_not_occurs s a hnot hs
  exact ⟨Function.update s x a, Function.update_self _ _ _, hs',
    c.satisfies_update_of_not_occurs (Function.update s x a) b hnot hs'⟩

theorem occurs_of_proper_reflexive_semanticFork (c : Constraint X A) (x : X) [Nonempty (A x)]
    (hrefl : ∀ a, (a, a) ∈ c.semanticFork x) (hproper : c.semanticFork x ≠ Set.univ) : x ∈ c.scopeVariables := by
  classical
  by_contra hnot
  obtain ⟨s, _, hs, _⟩ := hrefl (Classical.choice (inferInstance : Nonempty (A x)))
  exact hproper (c.semanticFork_eq_univ_of_not_occurs x ⟨s, hs⟩ hnot)

end ImpDichotomy.CSP.Heterogeneous.Constraint

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X] [∀ y, Nonempty (A y)]
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) {x : X}
    {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
    [∀ j, DecidableEq (Q.constraint j).Index]
    (G : ForkData Q (fun y => w (SplitVariable.parent x y)))

theorem congruence_eq_of_split_other_equivalent {y : X} (hy : y ≠ x)
    (p : OccurrenceAt P y) (q : OccurrenceAt Q (.inr ⟨y, hy⟩)) (side : Fin 2)
    (hinjP : Function.Injective (P.constraint p.val.constraint).scope)
    (hinjQ : Function.Injective (Q.constraint q.val.constraint).scope)
    (heq : (Q.constraint q.val.constraint).SemanticallyEquivalent
      ((P.constraint p.val.constraint).renameVariables (SplitVariable.parent x) (SplitVariable.rename x side)
        (SplitVariable.parent_rename x side))) : G.congruenceAt q = F.congruenceAt p := by
  apply OperationCongruence.ext
  intro a b
  rw [G.congruenceAt_iff_semanticFork q hinjQ a b, F.congruenceAt_iff_semanticFork p hinjP a b,
    Constraint.semanticFork_eq_of_predicate_eq heq,
    SplitVariable.semanticFork_renamed_other]

end ImpDichotomy.CSP.Heterogeneous.ForkData
