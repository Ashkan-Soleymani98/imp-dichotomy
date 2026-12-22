import ImpDichotomy.CSP.NativeTableLanguage
import ImpDichotomy.CSP.CopiedCoverSolutions

/-!
# Key covers from actual native bodies and backgrounds

The background uses only the displayed free names.  Its actual reduced
solutions project to a nonempty relation, while impossibility of a joint
reduced solution makes that relation disjoint from the body's projection.
The finite key-cover theorem then selects actual copied presentations.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open OrbitCover Relations

variable {X D : Type} [Fintype D] {E : X → Finset D} {m l : ℕ}

namespace System

noncomputable def namedPresentation [Finite X]
    (P : System X (fun x => (E x : Set D)) m) (free : Finset X) :
    OrbitCover.Presentation P.namedInstance (fun x : free => x.val) where
  carrier := X
  finite := inferInstance
  problem := P.namedInstance
  parent := id
  free := Subtype.val
  parent_free := fun _ => rfl
  constraint_parent := by
    intro c hc
    have heq : c.renameVariables id = c := by cases c; rfl
    rwa [heq]

theorem namedPresentation_relation [Finite X]
    (P : System X (fun x => (E x : Set D)) m) (G : Domains X D) (free : Finset X) :
    (P.namedPresentation free).relation G = boundaryRelation P.namedInstance G free := rfl

theorem namedBoundary_iff
    (P : System X (fun x => (E x : Set D)) m) (G : Domains X D)
    (hGE : ∀ x, G x ⊆ E x) (free : Finset X)
    (a : BoundaryValues G free) :
    a ∈ boundaryRelation P.namedInstance G free ↔
      ∃ s ∈ P.Solutions, (∀ x, (s x).val ∈ G x) ∧
        ∀ x : free, (s x.val).val = (a x).val := by
  constructor
  · rintro ⟨s, hs, hsG, hfree⟩
    let t : ∀ x, (E x : Set D) := fun x => ⟨s x, hGE x (hsG x)⟩
    exact ⟨t, (P.namedInstance_solution_iff t).mp hs, hsG, hfree⟩
  · rintro ⟨s, hs, hsG, hfree⟩
    exact ⟨fun x => (s x).val, (P.namedInstance_solution_iff s).mpr hs, hsG, hfree⟩

theorem namedBoundary_nonempty
    (P : System X (fun x => (E x : Set D)) m) (G : Domains X D)
    (hGE : ∀ x, G x ⊆ E x) (free : Finset X)
    (hne : (P.restrictedSolutions (fun x => {a | a.val ∈ G x})).Nonempty) :
    (boundaryRelation P.namedInstance G free).Nonempty := by
  obtain ⟨s, hs, hsG⟩ := hne
  exact ⟨fun x => ⟨(s x.val).val, hsG x.val⟩,
    (P.namedBoundary_iff G hGE free _).mpr ⟨s, hs, hsG, fun _ => rfl⟩⟩

theorem namedBoundary_disjoint_of_background_scopes
    (P : System X (fun x => (E x : Set D)) m)
    (Q : System X (fun x => (E x : Set D)) l) (G : Domains X D)
    (hGE : ∀ x, G x ⊆ E x) (free : Finset X)
    (hscope : ∀ j (i : (Q.constraint j).Index), (Q.constraint j).scope i ∈ free)
    (hjoint : ¬∃ s ∈ P.Solutions, s ∈ Q.Solutions ∧ ∀ x, (s x).val ∈ G x) :
    Disjoint (boundaryRelation Q.namedInstance G free)
      (boundaryRelation P.namedInstance G free) := by
  apply Set.disjoint_left.mpr
  intro a hQ hP
  obtain ⟨s, hs, hsG, hsf⟩ := (P.namedBoundary_iff G hGE free a).mp hP
  obtain ⟨t, ht, _, htf⟩ := (Q.namedBoundary_iff G hGE free a).mp hQ
  apply hjoint
  refine ⟨s, hs, ?_, hsG⟩
  intro j
  have heq : (fun i => s ((Q.constraint j).scope i)) =
      (fun i => t ((Q.constraint j).scope i)) := by
    funext i
    apply Subtype.ext
    let x : free := ⟨(Q.constraint j).scope i, hscope j i⟩
    exact (hsf x).trans (htf x).symm
  change (fun i => s ((Q.constraint j).scope i)) ∈ (Q.constraint j).relation
  rw [heq]
  exact ht j

theorem exists_namedKeyFamily [Finite X]
    (P : System X (fun x => (E x : Set D)) m)
    (Q : System X (fun x => (E x : Set D)) l) (G : Domains X D)
    (hGE : ∀ x, G x ⊆ E x) (free : Finset X)
    (hscope : ∀ j (i : (Q.constraint j).Index), (Q.constraint j).scope i ∈ free)
    (hne : (Q.restrictedSolutions (fun x => {a | a.val ∈ G x})).Nonempty)
    (hjoint : ¬∃ s ∈ P.Solutions, s ∈ Q.Solutions ∧ ∀ x, (s x).val ∈ G x) :
    Nonempty (KeyFamily P.namedInstance G (fun x : free => x.val)
      (boundaryRelation Q.namedInstance G free)) := by
  classical
  exact exists_keyFamily P.namedInstance G (fun x : free => x.val) Subtype.val_injective
    (boundaryRelation Q.namedInstance G free) (Q.namedBoundary_nonempty G hGE free hne)
    (P.namedPresentation free) (by
      rw [P.namedPresentation_relation]
      exact P.namedBoundary_disjoint_of_background_scopes Q G hGE free hscope hjoint)

end System
end ImpDichotomy.CSP.Heterogeneous
