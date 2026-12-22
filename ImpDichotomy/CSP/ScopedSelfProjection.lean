import ImpDichotomy.CSP.ScopedSubdirectSolutions

/-! # The actual full projected witness for domain-admissible tables -/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

theorem ScopedConstraint.project_self_of_admissible (c : ScopedConstraint X D)
    (domains : Domains X D) (hc : ∀ a ∈ c.table, c.Admissible domains a) :
    c.project domains c.scope = c := by
  rcases c with ⟨scope, table⟩
  have hf : table.filter (ScopedConstraint.Admissible ⟨scope, table⟩ domains) = table :=
    Finset.filter_eq_self.mpr hc
  have aux (T : Finset X) (hT : T = scope) (hsub : T ⊆ scope) :
      (⟨T, table.image (fun a x => a ⟨x.val, hsub x.property⟩)⟩ : ScopedConstraint X D) =
        ⟨scope, table⟩ := by
    subst T
    have hid : (fun (a : scope → D) (x : scope) => a ⟨x.val, hsub x.property⟩) = id := rfl
    rw [hid, Finset.image_id]
  change (⟨scope ∩ scope, (table.filter _).image _⟩ : ScopedConstraint X D) = _
  rw [hf]
  exact aux (scope ∩ scope) (Finset.inter_self _) Finset.inter_subset_left

namespace ScopedInstance

theorem isProjectedSubinstance_self (P : ScopedInstance X D)
    (hP : ∀ c ∈ P.constraints, ∀ a ∈ c.table, c.Admissible P.domains a) :
    P.IsProjectedSubinstance P := by
  refine ⟨Finset.Subset.refl _, fun _ _ => rfl, ?_⟩
  intro c hc
  exact ⟨c, hc, c.scope, c.project_self_of_admissible P.domains (hP c hc)⟩

theorem IsIrreducible.subdirect_of_not_fragmented_not_linked
    {P : ScopedInstance X D} (hirr : P.IsIrreducible)
    (hP : ∀ c ∈ P.constraints, ∀ a ∈ c.table, c.Admissible P.domains a)
    (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked) : P.HasSubdirectSolutions := by
  rcases hirr P (P.isProjectedSubinstance_self hP) with hfrag | hlinked | hsub
  · exact (hnf hfrag).elim
  · exact (hnl hlinked).elim
  · exact hsub

end ScopedInstance
end ImpDichotomy.CSP
