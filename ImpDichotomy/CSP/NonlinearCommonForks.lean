import ImpDichotomy.CSP.BipartiteNonlinearLinks

/-!
# Source 8.13, absorbing and central grouped-coordinate cases

The selected value, remaining free tuple and internal witness have
carriers D, E and F.  Forks are their actual common-witness relations.
The shared-right double formula is reflexive on every reduced selected
value, so source8.7 produces three reduced fork edges.  Transitivity of
the actual reduced fork collapses them to the required edge.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E F : Type} {k : ℕ}

def commonWitnessFork (R : D → E → F → Prop) : Set (D × D) :=
  {p | ∃ e, ∃ f, ∃ g, R p.1 e f ∧ R p.2 e g}

def reducedWitnessFork (R : D → E → F → Prop) (B : Set D) (C : Set E) (G : Set F) : Set (D × D) :=
  {p | p.1 ∈ B ∧ p.2 ∈ B ∧ ∃ e ∈ C, ∃ f ∈ G, ∃ g ∈ G, R p.1 e f ∧ R p.2 e g}

theorem reducedWitnessFork_subset (R : D → E → F → Prop) (B : Set D) (C : Set E) (G : Set F) :
    reducedWitnessFork R B C G ⊆ commonWitnessFork R := by
  rintro ⟨a, b⟩ ⟨_, _, e, _, f, _, g, _, hR₁, hR₂⟩
  exact ⟨e, f, g, hR₁, hR₂⟩

theorem reducedWitnessFork_of_shared_three_step
    {R : D → E → F → Prop} {B : Set D} {C : Set E} {G : Set F} {a b : D}
    (ha : a ∈ B) (hb : b ∈ B)
    (htrans : ∀ x y z, (x, y) ∈ reducedWitnessFork R B C G →
      (y, z) ∈ reducedWitnessFork R B C G → (x, z) ∈ reducedWitnessFork R B C G)
    (hpath : ∃ x ∈ B, ∃ y ∈ B, ∃ z₀ ∈ C ×ˢ (G ×ˢ G),
      ∃ z₁ ∈ C ×ˢ (G ×ˢ G), ∃ z₂ ∈ C ×ˢ (G ×ˢ G),
      sharedRight R a x z₀ ∧ sharedRight R x y z₁ ∧ sharedRight R y b z₂) :
    (a, b) ∈ reducedWitnessFork R B C G := by
  obtain ⟨x, hx, y, hy, z₀, hz₀, z₁, hz₁, z₂, hz₂, h₀, h₁, h₂⟩ := hpath
  have hax : (a, x) ∈ reducedWitnessFork R B C G :=
    ⟨ha, hx, z₀.1, hz₀.1, z₀.2.1, hz₀.2.1, z₀.2.2, hz₀.2.2, h₀⟩
  have hxy : (x, y) ∈ reducedWitnessFork R B C G :=
    ⟨hx, hy, z₁.1, hz₁.1, z₁.2.1, hz₁.2.1, z₁.2.2, hz₁.2.2, h₁⟩
  have hyb : (y, b) ∈ reducedWitnessFork R B C G :=
    ⟨hy, hb, z₂.1, hz₂.1, z₂.2.1, hz₂.2.1, z₂.2.2, hz₂.2.2, h₂⟩
  exact htrans a y b (htrans a x y hax hxy) hyb

theorem binaryAbsorbing_commonFork_iff
    {w : (Fin k → D) → D} {v : (Fin k → E) → E} {u : (Fin k → F) → F}
    (hw : IsIdempotent w) {B : Set D} (hB : IsSubuniverse w B)
    {C : Set E} (hC : IsSubuniverse v C) {G : Set F} (hG : IsSubuniverse u G)
    (term : AlgebraTerm k (Fin 2))
    (htC : AbsorbsWith v Set.univ C term) (htG : AbsorbsWith u Set.univ G term)
    {R : D → E → F → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (v y) (u z))
    (hred : ∀ a ∈ B, ∃ b ∈ C, ∃ t ∈ G, R a b t)
    (htrans : ∀ x y z, (x, y) ∈ reducedWitnessFork R B C G →
      (y, z) ∈ reducedWitnessFork R B C G → (x, z) ∈ reducedWitnessFork R B C G)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) :
    (a, b) ∈ commonWitnessFork R ↔ (a, b) ∈ reducedWitnessFork R B C G := by
  constructor
  · rintro ⟨e, f, g, hRa, hRb⟩
    have hGG := binaryAbsorbs_pair_with_term hG hG term htG htG
    have hCGG := binaryAbsorbs_pair_with_term hC hGG.closed term htC (absorbsWith_pair term htG htG)
    apply reducedWitnessFork_of_shared_three_step ha hb htrans
    exact reflexive_binaryAbsorbing_three_step hw hB (sharedRight_closed hR) hCGG ha hb
      (sharedRight_diagonal hred a ha) (sharedRight_diagonal hred b hb) ⟨(e, f, g), hRa, hRb⟩
  · exact fun h => reducedWitnessFork_subset R B C G h

theorem central_commonFork_iff [Finite E] [Finite F]
    {w : (Fin k → D) → D} {v : (Fin k → E) → E} {u : (Fin k → F) → F}
    (hw : IsIdempotent w) (hk : 2 ≤ k) {B : Set D} (hB : IsSubuniverse w B)
    {C : Set E} (hC : IsCenter v C) {G : Set F} (hG : IsCenter u G)
    {R : D → E → F → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (v y) (u z))
    (hred : ∀ a ∈ B, ∃ b ∈ C, ∃ t ∈ G, R a b t)
    (htrans : ∀ x y z, (x, y) ∈ reducedWitnessFork R B C G →
      (y, z) ∈ reducedWitnessFork R B C G → (x, z) ∈ reducedWitnessFork R B C G)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) :
    (a, b) ∈ commonWitnessFork R ↔ (a, b) ∈ reducedWitnessFork R B C G := by
  constructor
  · rintro ⟨e, f, g, hRa, hRb⟩
    obtain ⟨c, hc, t, ht, _⟩ := hred a ha
    have hGne : G.Nonempty := ⟨t, ht⟩
    have hGG := hG.pair_of_nonempty hG hGne hGne
    have hCGG := hC.pair_of_nonempty hGG ⟨c, hc⟩ ⟨(t, t), ht, ht⟩
    apply reducedWitnessFork_of_shared_three_step ha hb htrans
    exact reflexive_central_three_step hw hk hB (sharedRight_closed hR) hCGG ha hb
      (sharedRight_diagonal hred a ha) (sharedRight_diagonal hred b hb) ⟨(e, f, g), hRa, hRb⟩
  · exact fun h => reducedWitnessFork_subset R B C G h

end ImpDichotomy.CSP.AlgebraicReductions
