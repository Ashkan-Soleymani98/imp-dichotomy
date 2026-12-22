import ImpDichotomy.CSP.ScopedInstance

/-! # Extending an actual finite current-domain assignment without empty defaults -/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X]

theorem exists_domain_assignment_extension {V W : Finset X} (hsub : V ⊆ W)
    (domains : Domains X D) (hne : ∀ x : W, (domains x.val).Nonempty)
    (f : V → D) (hf : ∀ x, f x ∈ domains x.val) :
    ∃ g : ∀ x : W, (domains x.val : Set D),
      ∀ x : V, (g ⟨x.val, hsub x.property⟩).val = f x := by
  classical
  let g : ∀ x : W, (domains x.val : Set D) := fun x =>
    if h : x.val ∈ V then ⟨f ⟨x.val, h⟩, hf _⟩ else
      ⟨Classical.choose (hne x), Classical.choose_spec (hne x)⟩
  refine ⟨g, ?_⟩
  intro x
  simp only [g, dif_pos x.property]

end ImpDichotomy.CSP
