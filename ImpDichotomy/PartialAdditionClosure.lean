import ImpDichotomy.PartialAdditionEmbedding

/-! # The Taylor criterion as closure of an actual encoded carrier -/

namespace ImpDichotomy.PartialAddition

open scoped Classical

variable {D H : Type} [Fintype D] [AddCommGroup H] [Fintype H]

theorem hasTaylor_embedding_iff_add_closed (embed : D → H) (hinj : Function.Injective embed)
    (h0 : (0 : H)∈image embed) :
    HasTaylor (embeddingLanguage embed) ↔ ∀ a b : D,∃ c : D,embed a+embed b=embed c := by
  rw [hasTaylor_embedding_iff_image embed hinj]
  constructor
  · intro ht a b
    have ha : embed a∈image embed := (mem_image _ _).mpr ⟨a,rfl⟩
    have hb : embed b∈image embed := (mem_image _ _).mpr ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := (mem_image _ _).mp (add_closed_of_hasTaylor _ h0 ht ⟨_,ha⟩ ⟨_,hb⟩)
    exact ⟨c,hc.symm⟩
  · intro h
    apply hasTaylor_of_add_closed _ h0
    intro a b
    obtain ⟨x,hx⟩ := (mem_image _ _).mp a.property
    obtain ⟨y,hy⟩ := (mem_image _ _).mp b.property
    obtain ⟨z,hz⟩ := h x y
    exact (mem_image _ _).mpr ⟨z,by rw [← hx,← hy]; exact hz.symm⟩

end ImpDichotomy.PartialAddition
