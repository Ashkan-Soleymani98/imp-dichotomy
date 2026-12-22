import ImpDichotomy.CSP.AdjacentCongruences

/-!
# Cross-aligning a reflexive bridge with its right congruence

This is the first normalization in Zhuk Lemma 8.18.  When the diagonal
of a reflexive bridge is the right congruence, we construct a new bridge
with the same diagonal whose first and fourth coordinates are always
right-congruent.  Both branches are actual pp constructions, including
the existential construction when the direct intersection loses its
strict projection.  No optimality, WNU, or normalized bridge is assumed.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

private theorem bridge_of_reflexive_matching {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))}
    (hcompat : CompatibleRelation (Algebra.productOperation w w)
      (Algebra.productOperation w w) B)
    (hleft : ∀ a₁ a₂ a₁' a₂' b₁ b₂ : D,
      c.setoid.r a₁ a₁' → c.setoid.r a₂ a₂' →
      ((a₁, a₂), (b₁, b₂)) ∈ B → ((a₁', a₂'), (b₁, b₂)) ∈ B)
    (hright : ∀ a₁ a₂ b₁ b₂ b₁' b₂' : D,
      d.setoid.r b₁ b₁' → d.setoid.r b₂ b₂' →
      ((a₁, a₂), (b₁, b₂)) ∈ B → ((a₁, a₂), (b₁', b₂')) ∈ B)
    (href : BridgeReflexive B)
    (hmatch : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B →
      (c.setoid.r a₁ a₂ ↔ d.setoid.r b₁ b₂))
    (hstrict : ∃ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B ∧ ¬c.setoid.r a₁ a₂) :
    IsBridge c d B := by
  obtain ⟨a₁, a₂, b₁, b₂, hab, hnot⟩ := hstrict
  refine ⟨hcompat, hleft, hright, ?_, ?_, hmatch⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hc
      exact ⟨((a, b), (a, a)), hleft a a a b a a (c.setoid.refl a) hc (href a), rfl⟩
    · intro heq
      have hm : (a₁, a₂) ∈ Prod.fst '' B := ⟨_, hab, rfl⟩
      exact hnot ((Eq.to_iff (congrArg (fun R => (a₁, a₂) ∈ R) heq)).mpr hm)
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hd
      exact ⟨((a, a), (a, b)), hright a a a a a b (d.setoid.refl a) hd (href a), rfl⟩
    · intro heq
      have hm : (b₁, b₂) ∈ Prod.snd '' B := ⟨_, hab, rfl⟩
      have hd : d.setoid.r b₁ b₂ :=
        (Eq.to_iff (congrArg (fun R => (b₁, b₂) ∈ R) heq)).mpr hm
      exact hnot ((hmatch _ _ _ _ hab).mpr hd)

private theorem diagonal_eq_right {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hsub : bridgeDiagonal B ⊆ congruencePairs d) : bridgeDiagonal B = congruencePairs d := by
  apply Set.Subset.antisymm hsub
  rintro ⟨a, b⟩ hab
  exact hB.right_stable a a a a b b hab hab (href a)

def crossIntersection (B : Set ((D × D) × (D × D))) (d : OperationCongruence w) :
    Set ((D × D) × (D × D)) := {p | p ∈ B ∧ d.setoid.r p.1.1 p.2.2}

def crossExistential (B : Set ((D × D) × (D × D))) (d : OperationCongruence w) :
    Set ((D × D) × (D × D)) :=
  {p | ∃ z : D, ((p.1.1, p.1.2), (z, p.2.1)) ∈ B ∧ d.setoid.r p.1.1 p.2.2}

theorem IsBridge.exists_cross_aligned {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : bridgeDiagonal B = congruencePairs d) :
    ∃ N : Set ((D × D) × (D × D)), IsBridge c d N ∧ BridgeReflexive N ∧
      bridgeDiagonal N = congruencePairs d ∧
      ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ N → d.setoid.r a₁ b₂ := by
  classical
  have hcd (a b : D) (hab : c.setoid.r a b) : d.setoid.r a b := by
    have hmem : (a, b) ∈ bridgeDiagonal B :=
      hB.left_stable b b a a b b (c.setoid.symm hab) (c.setoid.symm hab) (href b)
    exact (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hdiag)).mp hmem
  let N₁ := crossIntersection B d
  have hN₁ref : BridgeReflexive N₁ := fun a => ⟨href a, d.setoid.refl a⟩
  have hN₁compat : CompatibleRelation (Algebra.productOperation w w)
      (Algebra.productOperation w w) N₁ := by
    intro a b hab
    exact ⟨hB.compatible a b (fun j => (hab j).1),
      d.compatible (fun j => (a j).1) (fun j => (b j).2) (fun j => (hab j).2)⟩
  have hN₁left : ∀ a₁ a₂ a₁' a₂' b₁ b₂ : D,
      c.setoid.r a₁ a₁' → c.setoid.r a₂ a₂' →
      ((a₁, a₂), (b₁, b₂)) ∈ N₁ → ((a₁', a₂'), (b₁, b₂)) ∈ N₁ := by
    intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab
    exact ⟨hB.left_stable _ _ _ _ _ _ ha₁ ha₂ hab.1,
      d.setoid.trans (d.setoid.symm (hcd _ _ ha₁)) hab.2⟩
  have hN₁right : ∀ a₁ a₂ b₁ b₂ b₁' b₂' : D,
      d.setoid.r b₁ b₁' → d.setoid.r b₂ b₂' →
      ((a₁, a₂), (b₁, b₂)) ∈ N₁ → ((a₁, a₂), (b₁', b₂')) ∈ N₁ := by
    intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab
    exact ⟨hB.right_stable _ _ _ _ _ _ hb₁ hb₂ hab.1, d.setoid.trans hab.2 hb₂⟩
  by_cases hstrict : ∃ a₁ a₂ b₁ b₂ : D,
      ((a₁, a₂), (b₁, b₂)) ∈ N₁ ∧ ¬c.setoid.r a₁ a₂
  · have hN₁ := bridge_of_reflexive_matching hN₁compat hN₁left hN₁right hN₁ref
      (fun _ _ _ _ h => hB.matching _ _ _ _ h.1) hstrict
    refine ⟨N₁, hN₁, hN₁ref, diagonal_eq_right hN₁ hN₁ref ?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      exact (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hdiag)).mp hab.1
    · intro _ _ _ _ hab; exact hab.2
  · have hrestricted (a₁ a₂ b₁ b₂ : D) (hab : ((a₁, a₂), (b₁, b₂)) ∈ B)
        (hcross : d.setoid.r a₁ b₂) : c.setoid.r a₁ a₂ := by
      by_contra hnot
      exact hstrict ⟨a₁, a₂, b₁, b₂, ⟨hab, hcross⟩, hnot⟩
    let N₂ := crossExistential B d
    have hN₂ref : BridgeReflexive N₂ := fun a => ⟨a, href a, d.setoid.refl a⟩
    have hN₂compat : CompatibleRelation (Algebra.productOperation w w)
        (Algebra.productOperation w w) N₂ := by
      intro a b hab
      choose z hz hcross using hab
      exact ⟨w z, hB.compatible a (fun j => (z j, (b j).1)) hz,
        d.compatible (fun j => (a j).1) (fun j => (b j).2) hcross⟩
    have hN₂left : ∀ a₁ a₂ a₁' a₂' b₁ b₂ : D,
        c.setoid.r a₁ a₁' → c.setoid.r a₂ a₂' →
        ((a₁, a₂), (b₁, b₂)) ∈ N₂ → ((a₁', a₂'), (b₁, b₂)) ∈ N₂ := by
      rintro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ ⟨z, hz, hcross⟩
      exact ⟨z, hB.left_stable _ _ _ _ _ _ ha₁ ha₂ hz,
        d.setoid.trans (d.setoid.symm (hcd _ _ ha₁)) hcross⟩
    have hN₂right : ∀ a₁ a₂ b₁ b₂ b₁' b₂' : D,
        d.setoid.r b₁ b₁' → d.setoid.r b₂ b₂' →
        ((a₁, a₂), (b₁, b₂)) ∈ N₂ → ((a₁, a₂), (b₁', b₂')) ∈ N₂ := by
      rintro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ ⟨z, hz, hcross⟩
      exact ⟨z, hB.right_stable _ _ _ _ _ _ (d.setoid.refl z) hb₁ hz,
        d.setoid.trans hcross hb₂⟩
    have hN₂match : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ N₂ →
        (c.setoid.r a₁ a₂ ↔ d.setoid.r b₁ b₂) := by
      rintro a₁ a₂ b₁ b₂ ⟨z, hz, hcross⟩
      constructor
      · intro hc
        have hzb : d.setoid.r z b₁ := (hB.matching _ _ _ _ hz).mp hc
        have hdiagmem : (a₁, b₁) ∈ bridgeDiagonal B :=
          hB.right_stable _ _ _ _ _ _ hzb (d.setoid.refl b₁)
            (hB.left_stable _ _ _ _ _ _ (c.setoid.refl a₁) (c.setoid.symm hc) hz)
        have hab : d.setoid.r a₁ b₁ :=
          (Eq.to_iff (congrArg (fun R => (a₁, b₁) ∈ R) hdiag)).mp hdiagmem
        exact d.setoid.trans (d.setoid.symm hab) hcross
      · intro hd
        exact hrestricted _ _ _ _ hz (d.setoid.trans hcross (d.setoid.symm hd))
    have hN₂strict : ∃ a₁ a₂ b₁ b₂ : D,
        ((a₁, a₂), (b₁, b₂)) ∈ N₂ ∧ ¬c.setoid.r a₁ a₂ := by
      obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.left_projection
      obtain ⟨⟨⟨a₁, a₂⟩, ⟨z, b₁⟩⟩, hab, heq⟩ := hp
      have ha₁ : a₁ = p.1 := congrArg Prod.fst heq
      have ha₂ : a₂ = p.2 := congrArg Prod.snd heq
      subst a₁; subst a₂
      exact ⟨p.1, p.2, b₁, p.1, ⟨z, hab, d.setoid.refl _⟩, hpnot⟩
    have hN₂ := bridge_of_reflexive_matching hN₂compat hN₂left hN₂right hN₂ref hN₂match hN₂strict
    refine ⟨N₂, hN₂, hN₂ref, diagonal_eq_right hN₂ hN₂ref ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨z, hz, hcross⟩
      exact hcross
    · rintro a₁ a₂ b₁ b₂ ⟨z, hz, hcross⟩
      exact hcross

end ImpDichotomy.CSP.Relations
