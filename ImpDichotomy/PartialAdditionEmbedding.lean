import ImpDichotomy.PartialAdditionSubgroup
import ImpDichotomy.Algebra.TernaryTransport

/-! # The subgroup criterion on actual injectively embedded finite domains -/

namespace ImpDichotomy.PartialAddition

open scoped Classical

variable {D H : Type} [Fintype D] [AddCommGroup H] [Fintype H]

noncomputable def embeddingTable (embed : D → H) : Finset (Fin 3 → D) :=
  Finset.univ.filter (fun a => embed (a 0)+embed (a 1)=embed (a 2))

noncomputable def embeddingLanguage (embed : D → H) : Language D := ternaryLanguage (embeddingTable embed)

noncomputable def image (embed : D → H) : Finset H := Finset.univ.image embed

@[simp] theorem mem_image (embed : D → H) (h : H) : h∈image embed ↔ ∃ a,embed a=h := by
  simp [image]

noncomputable def imageEquiv (embed : D → H) (hinj : Function.Injective embed) : D ≃ image embed :=
  Equiv.ofBijective (fun a => ⟨embed a,(mem_image embed _).mpr ⟨a,rfl⟩⟩) (by
    constructor
    · intro a b h
      exact hinj (congrArg Subtype.val h)
    · intro b
      obtain ⟨a,ha⟩ := (mem_image embed b.val).mp b.property
      exact ⟨a,Subtype.ext ha⟩)

@[simp] theorem imageEquiv_val (embed : D → H) (hinj : Function.Injective embed) (a : D) :
    (imageEquiv embed hinj a).val=embed a := rfl

theorem hasTaylor_embedding_iff_image (embed : D → H) (hinj : Function.Injective embed) :
    HasTaylor (embeddingLanguage embed) ↔ HasTaylor (language (image embed)) := by
  apply hasTaylor_ternary_equiv (embeddingTable embed) ((language (image embed)).table (0 : Fin 1))
    (imageEquiv embed hinj)
  intro a
  simp [embeddingTable,language,Function.comp_def]

theorem hasTaylor_embedding_iff_subgroup (embed : D → H) (hinj : Function.Injective embed)
    (h0 : (0 : H)∈image embed) :
    HasTaylor (embeddingLanguage embed) ↔ ∃ G : AddSubgroup H,(↑(image embed) : Set H)=(G : Set H) :=
  (hasTaylor_embedding_iff_image embed hinj).trans (hasTaylor_iff_subgroup (image embed) h0)

theorem induced_embedding_eq (embed : D → H) (A : Finset D) :
    (embeddingLanguage embed).induced A=embeddingLanguage (fun a : A => embed a.val) := by
  change (⟨1,fun _ => 3,fun _ => Finset.univ.filter
    (fun a : Fin 3 → A => (fun j => (a j).val)∈embeddingTable embed)⟩ : Language A)=
    ⟨1,fun _ => 3,fun _ => embeddingTable (fun a : A => embed a.val)⟩
  congr 1
  funext r
  ext a
  simp [embeddingTable]

theorem hasTaylor_induced_embedding_iff_subgroup (embed : D → H) (hinj : Function.Injective embed)
    (A : Finset D) (h0 : (0 : H)∈image (fun a : A => embed a.val)) :
    HasTaylor ((embeddingLanguage embed).induced A) ↔
      ∃ G : AddSubgroup H,(↑(image (fun a : A => embed a.val)) : Set H)=(G : Set H) := by
  rw [induced_embedding_eq]
  exact hasTaylor_embedding_iff_subgroup _ (hinj.comp Subtype.val_injective) h0

end ImpDichotomy.PartialAddition
