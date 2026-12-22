import ImpDichotomy.CSP.CongruenceCharacteristics

/-!
# Characteristics unchanged by retained congruences and strict upper additions

Retaining every old congruence while adding only congruences above old
ones preserves the family of minima. If each genuinely new congruence
lies strictly above an old congruence nonadjacent to every old minimum,
the second characteristic is preserved too. This is the finite order
argument used for the non-MinVar old names in source 9.14; the actual T3
table classification is separate from these pure order lemmas.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

theorem minimalMembers_eq_of_retained_refinement {S T : Set α}
    (hretain : S⊆T) (hrefine : ∀ a∈T,∃ b∈S,b≤a) : minimalMembers T=minimalMembers S := by
  apply Set.Subset.antisymm
  · rintro a ⟨ha,hmin⟩
    obtain ⟨b,hb,hba⟩ := hrefine a ha
    have hab := hmin b (hretain hb) hba
    have heq : a=b := le_antisymm hab hba
    exact ⟨heq.symm ▸ hb,fun b hb hba => hmin b (hretain hb) hba⟩
  · rintro a ⟨ha,hmin⟩
    refine ⟨hretain ha,?_⟩
    intro b hb hba
    obtain ⟨c,hc,hcb⟩ := hrefine b hb
    exact (hmin c hc (hcb.trans hba)).trans hcb

def nonAdjacentMinimumCandidates (adjacent : α → α → Prop) (S : Set α) : Set α :=
  {a | a∈S ∧ ∀ d∈minimalMembers S,¬adjacent a d}

theorem second_minimalMembers_eq_of_retained_upper_additions
    (adjacent : α → α → Prop) {S T : Set α} (hretain : S⊆T)
    (hnew : ∀ a∈T,a∈S ∨ ∃ b∈S,b<a ∧ ∀ d∈minimalMembers S,¬adjacent b d) :
    minimalMembers (nonAdjacentMinimumCandidates adjacent T)=
      minimalMembers (nonAdjacentMinimumCandidates adjacent S) := by
  have hfirst : minimalMembers T=minimalMembers S :=
    minimalMembers_eq_of_retained_refinement hretain (by
      intro a ha
      rcases hnew a ha with ha | ⟨b,hb,hba,_⟩
      · exact ⟨a,ha,le_rfl⟩
      · exact ⟨b,hb,hba.le⟩)
  apply minimalMembers_eq_of_retained_refinement
  · rintro a ⟨ha,hbad⟩
    exact ⟨hretain ha,by rwa [hfirst]⟩
  · rintro a ⟨ha,hbad⟩
    rcases hnew a ha with ha | ⟨b,hb,hba,hbBad⟩
    · exact ⟨a,⟨ha,by rwa [←hfirst]⟩,le_rfl⟩
    · exact ⟨b,⟨hb,hbBad⟩,hba.le⟩

end ImpDichotomy.CSP.CharacteristicOrder
