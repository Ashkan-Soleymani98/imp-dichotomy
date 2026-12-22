import ImpDichotomy.CSP.CharacteristicRanks

/-! # Strict progress through the source's secondary comparison -/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

theorem familyStrict_of_strict_refinement {S T : Set α}
    (hne : S.Nonempty) (hS : InclusionAntichain S)
    (hrefine : ∀ a∈T,∃ b∈S,b<a) : FamilyStrict T S := by
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hba⟩ := hrefine a ha
    exact ⟨b,hb,hba.le⟩
  · intro hback
    obtain ⟨q,hq⟩ := hne
    obtain ⟨a,ha,haq⟩ := hback q hq
    obtain ⟨b,hb,hba⟩ := hrefine a ha
    have hbq := hS b hb q hq (hba.le.trans haq)
    exact (not_lt_of_ge haq) (hbq ▸ hba)

theorem strictStep_of_secondary_strict {mask : Set α → Set α}
    (hmask : ∀ S,UpwardClosed (mask S)) {p q : Characteristic α}
    (hp : Valid p) (hq : Valid q) (hfirst : p.1=q.1)
    (hsecond : FamilyStrict p.2 q.2 ∨ FamilyStrict (p.2\mask p.1) (q.2\mask p.1)) :
    StrictStep mask p q := by
  apply (strictStep_iff_step_ne hmask hp hq).mpr
  constructor
  · refine Or.inr ⟨hfirst,?_⟩
    rcases hsecond with hsecond | hsecond
    · exact Or.inl hsecond.1
    · exact (secondary_iff (hmask p.1)).mpr (Or.inr hsecond)
  · intro heq
    subst q
    rcases hsecond with hsecond | hsecond
    · exact hsecond.2 (FamilyLe.refl _)
    · exact hsecond.2 (FamilyLe.refl _)

end ImpDichotomy.CSP.CharacteristicOrder
