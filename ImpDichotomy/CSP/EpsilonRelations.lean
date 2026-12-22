import ImpDichotomy.CSP.BridgeCoordinateForks

/-!
# The actual epsilon pp relation in Zhuk Lemma 8.18

A transfer relates the two first coordinates of two original bridge
tuples sharing their second coordinate.  Epsilon uses two such transfers
with the same pair of first coordinates.  This is exactly the four-copy
formula from the source, retaining every existential witness.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def epsilonTransfer (B : Set ((D × D) × (D × D))) : Set ((D × D) × (D × D)) :=
  {p | ∃ x y y' : D, ((p.1.1, x), (p.2.1, y)) ∈ B ∧
    ((p.1.2, x), (p.2.2, y')) ∈ B}

def epsilonRelation (B : Set ((D × D) × (D × D))) : Set ((D × D) × (D × D)) :=
  {p | ∃ z z' : D, ((z, z'), p.1) ∈ epsilonTransfer B ∧ ((z, z'), p.2) ∈ epsilonTransfer B}

theorem epsilonRelation_symm (B : Set ((D × D) × (D × D))) {p q : D × D}
    (hpq : (p, q) ∈ epsilonRelation B) : (q, p) ∈ epsilonRelation B := by
  obtain ⟨z, z', hp, hq⟩ := hpq
  exact ⟨z, z', hq, hp⟩

theorem epsilonRelation_reflexive {B : Set ((D × D) × (D × D))}
    (href : BridgeReflexive B) : BridgeReflexive (epsilonRelation B) := by
  intro a
  exact ⟨a, a, ⟨a, a, a, href a, href a⟩, ⟨a, a, a, href a, href a⟩⟩

theorem epsilonRelation_compatible {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) :
    CompatibleRelation (Algebra.productOperation w w) (Algebra.productOperation w w)
      (epsilonRelation B) := by
  classical
  intro a b hab
  choose z z' hp hq using hab
  choose x y y' h₁ h₂ using hp
  choose u v v' h₃ h₄ using hq
  exact ⟨w z, w z',
    ⟨w x, w y, w y', hB.compatible (fun j => (z j, x j)) (fun j => ((a j).1, y j)) h₁,
      hB.compatible (fun j => (z' j, x j)) (fun j => ((a j).2, y' j)) h₂⟩,
    ⟨w u, w v, w v', hB.compatible (fun j => (z j, u j)) (fun j => ((b j).1, v j)) h₃,
      hB.compatible (fun j => (z' j, u j)) (fun j => ((b j).2, v' j)) h₄⟩⟩

theorem epsilonRelation_left_stable {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    (a₁ a₂ a₁' a₂' b₁ b₂ : D) (ha₁ : d.setoid.r a₁ a₁') (ha₂ : d.setoid.r a₂ a₂')
    (hab : ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation B) :
    ((a₁', a₂'), (b₁, b₂)) ∈ epsilonRelation B := by
  obtain ⟨z, z', ⟨x, y, y', h₁, h₂⟩, hq⟩ := hab
  exact ⟨z, z', ⟨x, y, y',
    hB.right_stable _ _ _ _ _ _ ha₁ (d.setoid.refl y) h₁,
    hB.right_stable _ _ _ _ _ _ ha₂ (d.setoid.refl y') h₂⟩, hq⟩

theorem epsilonRelation_right_stable {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    (a₁ a₂ b₁ b₂ b₁' b₂' : D) (hb₁ : d.setoid.r b₁ b₁') (hb₂ : d.setoid.r b₂ b₂')
    (hab : ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation B) :
    ((a₁, a₂), (b₁', b₂')) ∈ epsilonRelation B := by
  exact epsilonRelation_symm B (epsilonRelation_left_stable hB _ _ _ _ _ _ hb₁ hb₂
    (epsilonRelation_symm B hab))

/-- Both strict-projection witnesses and the enlarging diagonal witness
come from a single actual original tuple. -/
theorem epsilonRelation_witnesses {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d) :
    (∃ a b : D, ¬d.setoid.r a b ∧ ((a, b), (a, b)) ∈ epsilonRelation B) ∧
      ∃ a b : D, ¬d.setoid.r a b ∧ (a, b) ∈ bridgeDiagonal (epsilonRelation B) := by
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.right_projection
  obtain ⟨⟨a₁, a₂⟩, hab⟩ := mem_rightProjection_iff.mp hp
  have ha₁a₂ : d.setoid.r a₁ a₂ := hleft (show (a₁, a₂) ∈ Prod.fst '' B from ⟨_, hab, rfl⟩)
  have ha₁b₂ := hcross _ _ _ _ hab
  have hn₁ : ¬d.setoid.r p.1 a₁ := fun hd => hpnot (d.setoid.trans hd ha₁b₂)
  have hn₂ : ¬d.setoid.r p.1 a₂ := fun hd =>
    hpnot (d.setoid.trans hd (d.setoid.trans (d.setoid.symm ha₁a₂) ha₁b₂))
  constructor
  · exact ⟨p.1, a₂, hn₂, a₁, a₂, ⟨a₂, p.2, a₂, hab, href a₂⟩,
      ⟨a₂, p.2, a₂, hab, href a₂⟩⟩
  · exact ⟨p.1, a₁, hn₁, a₁, a₁, ⟨a₂, p.2, p.2, hab, hab⟩,
      ⟨a₁, a₁, a₁, href a₁, href a₁⟩⟩

end ImpDichotomy.CSP.Relations
