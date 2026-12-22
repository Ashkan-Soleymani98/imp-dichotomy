import ImpDichotomy.CSP.ComponentCopySystems
import ImpDichotomy.CSP.SplitForkReadback

/-!
# Exact semantic forks at actual fresh T3 copy names

Updating a selected fresh copy commutes with the literal copied-assignment
readback. Hence the semantic fork of a renamed constraint at that fresh
name is exactly the original physical-variable fork, including tables
that are actual compatible covers. This is a concrete readback lemma for
the source-9.14 table classification, with no congruence correspondence
assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ComponentCopy

variable {X : Type} {A : X → Type} [DecidableEq X]

theorem copyRead_update_selected (selected : Finset X) (x : selected)
    (a : ∀ y,A (parent selected y)) (b : A x.val) :
    copyRead selected (Function.update a (.inr x) b)=
      Function.update (copyRead selected a) x.val b := by
  funext z
  by_cases hzx : z=x.val
  · subst z
    rw [copyRead_selected,Function.update_self,Function.update_self]
  · by_cases hz : z∈selected
    · rw [Function.update_of_ne hzx,copyRead_selected selected _ ⟨z,hz⟩,
        copyRead_selected selected a ⟨z,hz⟩]
      exact Function.update_of_ne
        (show (Sum.inr ⟨z,hz⟩ : Variable selected)≠Sum.inr x from
          fun h => hzx (congrArg (parent selected) h)) _ _
    · rw [copyRead_other selected _ hz,Function.update_of_ne hzx,copyRead_other selected a hz]
      exact Function.update_of_ne (by intro h; cases h) _ _

theorem semanticFork_renamed_copy (c : Constraint X A) (selected : Finset X) (x : selected) :
    (c.renameVariables (parent selected) (copy selected) (parent_copy selected)).semanticFork (.inr x)=
      c.semanticFork x.val := by
  apply Set.Subset.antisymm
  · rintro ⟨a,b⟩ ⟨s,hsx,hs,hup⟩
    refine ⟨copyRead selected s,?_,?_,?_⟩
    · rw [copyRead_selected]
      exact hsx
    · exact (c.renamed_satisfies_iff _ _ _ s).mp hs
    · have h := (c.renamed_satisfies_iff _ _ _ _).mp hup
      change c.Satisfies (copyRead selected (Function.update s (.inr x) b)) at h
      rwa [copyRead_update_selected] at h
  · rintro ⟨a,b⟩ ⟨s,hsx,hs,hup⟩
    refine ⟨fun y => s (parent selected y),hsx,?_,?_⟩
    · exact (c.renamed_pullback_satisfies_iff _ _ _ s).mpr hs
    · rw [Constraint.renamed_satisfies_iff]
      change c.Satisfies (copyRead selected (Function.update (fun y => s (parent selected y)) (.inr x) b))
      rw [copyRead_update_selected,copyRead_pullback]
      exact hup

end ImpDichotomy.CSP.Heterogeneous.ComponentCopy
