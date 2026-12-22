import ImpDichotomy.CSP.NativeScopedConnectivity

/-! # Actual incidence paths exclude physical fragmentation -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m : ℕ} {P : System X A m}

theorem ConstraintPath.sameSide_of_separated_scopes (region : Set X)
    (hsep : ∀ j, (∀ i, (P.constraint j).scope i ∈ region) ∨
      (∀ i, (P.constraint j).scope i ∉ region))
    {x y : X} (path : ConstraintPath P x y) : x ∈ region ↔ y ∈ region := by
  induction path with
  | nil => exact Iff.rfl
  | transport h => cases h; exact Iff.rfl
  | step j i i' =>
    rcases hsep j with h | h
    · exact iff_of_true (h i) (h i')
    · exact iff_of_false (h i) (h i')
  | append p q ihp ihq => exact ihp.trans ihq

section Physical

variable {D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {B : X → Finset D}

theorem System.toScoped_occurs_iff (Q : System X (fun x => (B x : Set D)) m) (x : X) :
    Q.toScoped.Occurs x ↔ Q.Occurs x := by
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨⟨⟨j, i⟩, hi⟩⟩
  · rintro ⟨⟨j, i⟩, rfl⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

theorem System.toScoped_not_fragmented_of_paths
    (Q : System X (fun x => (B x : Set D)) m)
    (hpaths : ∀ {x y}, Q.Occurs x → Q.Occurs y → Nonempty (ConstraintPath Q x y)) :
    ¬Q.toScoped.IsFragmented := by
  rintro ⟨region, _, ⟨x, hx, hxocc⟩, ⟨y, hy, hyocc⟩, hsep⟩
  obtain ⟨path⟩ := hpaths ((Q.toScoped_occurs_iff x).mp hxocc) ((Q.toScoped_occurs_iff y).mp hyocc)
  have hsplit : ∀ j, (∀ i, (Q.constraint j).scope i ∈ (region : Set X)) ∨
      (∀ i, (Q.constraint j).scope i ∉ (region : Set X)) := by
    intro j
    rcases hsep _ (List.mem_ofFn.mpr ⟨j, rfl⟩) with h | h
    · exact Or.inl (fun i => h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · exact Or.inr (fun i => (Finset.mem_sdiff.mp
        (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2)
  exact (Finset.mem_sdiff.mp hy).2 ((path.sameSide_of_separated_scopes region hsplit).mp hx)

theorem System.IsCrucial.toScoped_not_fragmented
    (Q : System X (fun x => (B x : Set D)) m)
    [∀ j, DecidableEq (Q.constraint j).Index]
    {r : ℕ} {w : ∀ x, (Fin r → (B x : Set D)) → (B x : Set D)}
    {D' : ∀ x, Set (B x : Set D)} (hcr : Q.IsCrucial w D') : ¬Q.toScoped.IsFragmented :=
  Q.toScoped_not_fragmented_of_paths (fun hx hy => hcr.path_between_occurring hx hy)

theorem System.IsCrucial.subdirect_solutions_of_irreducible_not_linked
    (Q : System X (fun x => (B x : Set D)) m)
    [∀ j, DecidableEq (Q.constraint j).Index]
    {r : ℕ} {w : ∀ x, (Fin r → (B x : Set D)) → (B x : Set D)}
    {D' : ∀ x, Set (B x : Set D)} (hcr : Q.IsCrucial w D')
    (hirr : Q.toScoped.IsIrreducible) (hnl : ¬Q.IsLinked) : IsSubdirectRelation Q.Solutions := by
  apply Q.toScoped_hasSubdirectSolutions_iff.mp
  exact hirr.subdirect_of_not_fragmented_not_linked Q.toScoped_tables_admissible
    (hcr.toScoped_not_fragmented Q) (fun h => hnl (Q.native_isLinked_of_toScoped_isLinked h))

end Physical
end ImpDichotomy.CSP.Heterogeneous
