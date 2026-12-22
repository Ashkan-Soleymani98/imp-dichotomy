import ImpDichotomy.CSP.ComponentCopyForkReadback

/-! # Exact semantic forks at unchanged original T3 names -/

namespace ImpDichotomy.CSP.Heterogeneous.ComponentCopy

variable {X : Type} {A : X → Type} [DecidableEq X]

theorem copyRead_update_other (selected : Finset X) (x : X) (hx : x∉selected)
    (a : ∀ y,A (parent selected y)) (b : A x) :
    copyRead selected (Function.update a (.inl x) b)=Function.update (copyRead selected a) x b := by
  funext z
  by_cases hzx : z=x
  · subst z
    rw [copyRead_other selected _ hx,Function.update_self,Function.update_self]
  · by_cases hz : z∈selected
    · rw [Function.update_of_ne hzx,copyRead_selected selected _ ⟨z,hz⟩,copyRead_selected selected a ⟨z,hz⟩]
      exact Function.update_of_ne (by intro h; cases h) _ _
    · rw [Function.update_of_ne hzx,copyRead_other selected _ hz,copyRead_other selected a hz]
      exact Function.update_of_ne
        (show (Sum.inl z : Variable selected)≠Sum.inl x from fun h => hzx (Sum.inl.inj h)) _ _

theorem semanticFork_renamed_other (c : Constraint X A) (selected : Finset X)
    (x : X) (hx : x∉selected) :
    (c.renameVariables (parent selected) (copy selected) (parent_copy selected)).semanticFork (.inl x)=
      c.semanticFork x := by
  apply Set.Subset.antisymm
  · rintro ⟨a,b⟩ ⟨s,hsx,hs,hup⟩
    refine ⟨copyRead selected s,?_,?_,?_⟩
    · rw [copyRead_other selected s hx]
      exact hsx
    · exact (c.renamed_satisfies_iff _ _ _ s).mp hs
    · have h := (c.renamed_satisfies_iff _ _ _ _).mp hup
      change c.Satisfies (copyRead selected (Function.update s (.inl x) b)) at h
      rwa [copyRead_update_other selected x hx] at h
  · rintro ⟨a,b⟩ ⟨s,hsx,hs,hup⟩
    refine ⟨fun y => s (parent selected y),hsx,?_,?_⟩
    · exact (c.renamed_pullback_satisfies_iff _ _ _ s).mpr hs
    · rw [Constraint.renamed_satisfies_iff]
      change c.Satisfies (copyRead selected (Function.update (fun y => s (parent selected y)) (.inl x) b))
      rw [copyRead_update_other selected x hx,copyRead_pullback]
      exact hup

theorem oldRead_update_old (selected : Finset X) (x : X)
    (a : ∀ y,A (parent selected y)) (b : A x) :
    oldRead selected (Function.update a (.inl x) b)=Function.update (oldRead selected a) x b := by
  funext z
  by_cases hzx : z=x
  · subst z
    simp only [oldRead,Function.update_self]
  · simp only [oldRead,Function.update_of_ne hzx,
      Function.update_of_ne (show (Sum.inl z : Variable selected)≠Sum.inl x from fun h => hzx (Sum.inl.inj h))]

theorem semanticFork_renamed_old (c : Constraint X A) (selected : Finset X) (x : X) :
    (c.renameVariables (parent selected) Sum.inl (fun _ => rfl)).semanticFork (.inl x)=c.semanticFork x := by
  apply Set.Subset.antisymm
  · rintro ⟨a,b⟩ ⟨s,hsx,hs,hup⟩
    refine ⟨oldRead selected s,hsx,hs,?_⟩
    change c.Satisfies (oldRead selected (Function.update s (.inl x) b)) at hup
    rwa [oldRead_update_old] at hup
  · rintro ⟨a,b⟩ ⟨s,hsx,hs,hup⟩
    refine ⟨fun y => s (parent selected y),hsx,?_,?_⟩
    · exact (c.renamed_pullback_satisfies_iff _ _ _ s).mpr hs
    · change c.Satisfies (oldRead selected (Function.update (fun y => s (parent selected y)) (.inl x) b))
      rw [oldRead_update_old]
      exact hup

end ImpDichotomy.CSP.Heterogeneous.ComponentCopy
