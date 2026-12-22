import ImpDichotomy.CSP.CongruenceCharacteristics

/-! # Minimal families retained without retaining every larger member -/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α] [Finite α]

theorem minimalMembers_eq_of_minima_retained {S T : Set α}
    (hretain : minimalMembers S⊆T) (hrefine : ∀ a∈T,∃ b∈S,b≤a) :
    minimalMembers T=minimalMembers S := by
  apply Set.Subset.antisymm
  · rintro a ⟨ha,hmin⟩
    obtain ⟨b,hb,hba⟩ := hrefine a ha
    obtain ⟨c,hc,hcb⟩ := exists_minimalMember_below hb
    have hac := hmin c (hretain hc) (hcb.trans hba)
    have heq : a=c := le_antisymm hac (hcb.trans hba)
    exact heq.symm ▸ hc
  · rintro a ⟨ha,hmin⟩
    refine ⟨hretain ⟨ha,hmin⟩,?_⟩
    intro b hb hba
    obtain ⟨c,hc,hcb⟩ := hrefine b hb
    exact (hmin c hc (hcb.trans hba)).trans hcb

end ImpDichotomy.CSP.CharacteristicOrder
